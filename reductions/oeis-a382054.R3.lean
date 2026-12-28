import OMAStatements.S_oeis_a382054
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic

-- Reduction oeis-a382054.R3 of A382054: strict subpandigital oblong numbers in base n
-- Credit: @Dick393
-- Proves all 43 finite admissible bases 4 < n <= 61 via pure-Bool pigeonhole and native GMP
-- rfl certificates (witness_cert), advancing the open reduction thresholds to
-- H1 (r >= 16, base 4r >= 64), H2 (r >= 16, base 4r+1 >= 65), and H3 (r >= 15, base 4r+2 >= 62),
-- with an expansion slot for bases b >= 62.
-- Finite witness provenance (all 43 independently kernel-verified by witness_cert below):
--   * Bases 5..25, 28, 32: OEIS A382054 (@azmiozgen) and our merged R1 (PR 296942).
--   * Bases 26, 29, 30, 33, 34, 36, 37: our merged R1 (PR 296942).
--   * Bases 38, 40, 41, 42, 44, 49: independently discovered by our search.
--   * Bases 45, 46, 48, 50, 52, 53, 54, 56, 57, 58, 60, 61: witness integers m reused under
--     Apache-2.0 from merged R2 (@Cameron-Lyons, PR 335135), independently verified here.
-- Incremental structural results beyond R1:
--   * Base infrastructure: mod-4 == 3 impossibility, square-discriminant ofDigits equivalence,
--     and quantization gap (no 1-miss).
--   * Suite G1: carry-free block digit splitting and center dual coupling.
--   * Suite G2: tight root bounds, digitwise getD coupling, and H2 2-adic / odd prime-power lock.
--   * Suite G3: zero-carry strict subpandigital mod-4 locking and negative Pell obstruction.
--   * Suite D2: unified odd-square H2 exact Nat.digits formula, miss=3/forb=0, and sharp k = 2 ceiling.
--   * Suite D3: 100% even-base sharp ceiling exact Nat.digits theorem (all even bases b >= 8 and
--     admissible even bases b >= 6).

namespace OMA.R_oeis_a382054_R3

def H1 : Prop :=
  ∀ r : ℕ, 16 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r - 1)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r) L + 1)

def H2 : Prop :=
  ∀ r : ℕ, 16 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r + 1) L + 1)

def H3 : Prop :=
  ∀ r : ℕ, 15 ≤ r →
    ∃ L : List ℕ,
      L.Perm (List.range (4 * r + 1)) ∧
      L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits (4 * r + 2) L + 1)

lemma two_mul_sum_range : ∀ k : ℕ, 2 * (List.range k).sum = k * (k - 1)
  | 0 => rfl
  | k + 1 => by
    rw [List.range_succ, List.sum_append, List.sum_singleton, Nat.mul_add, two_mul_sum_range k]
    cases k with
    | zero => rfl
    | succ m => simp; ring

lemma mul_succ_mod_two (m : ℕ) : (m * (m + 1)) % 2 = 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · rw [Nat.mul_mod, h, Nat.zero_mul]
  · have h1 : (m + 1) % 2 = 0 := by omega
    rw [Nat.mul_mod, h1, Nat.mul_zero]

lemma digit_sum_mod_pred {n m : ℕ} (hn : 2 ≤ n)
    (hperm : (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1))) :
    m * (m + 1) ≡ (List.range (n - 1)).sum [MOD (n - 1)] := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [Nat.ModEq, Nat.mod_one, Nat.mod_one]
  · have hmod : n % (n - 1) = 1 := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt (by omega)
    have hcong : m * (m + 1) ≡ (Nat.digits n (m * (m + 1))).sum [MOD (n - 1)] :=
      Nat.modEq_digits_sum (n - 1) n hmod (m * (m + 1))
    rwa [hperm.sum_eq] at hcong

lemma no_subpandigital_of_mod_four_eq_three {n m : ℕ} (hmod : n % 4 = 3) :
    ¬ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  intro hperm
  have hn2 : n % 2 = 1 := by omega
  have hcong : m * (m + 1) ≡ (Nat.digits n (m * (m + 1))).sum [MOD 2] :=
    Nat.modEq_digits_sum 2 n hn2 (m * (m + 1))
  have hsum_eq : (Nat.digits n (m * (m + 1))).sum = (List.range (n - 1)).sum :=
    hperm.sum_eq
  have h2sum := two_mul_sum_range (n - 1)
  have hodd : (List.range (n - 1)).sum % 2 = 1 := by
    obtain ⟨q, hq⟩ : ∃ q : ℕ, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    subst hq
    have h1 : 4 * q + 3 - 1 = 4 * q + 2 := by omega
    have h2 : 4 * q + 2 - 1 = 4 * q + 1 := by omega
    rw [h1, h2] at h2sum
    have hmul : (4 * q + 2) * (4 * q + 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by ring
    have hval : (List.range (4 * q + 2)).sum = (2 * q + 1) * (4 * q + 1) := by omega
    have hq1 : (2 * q + 1) % 2 = 1 := by omega
    have hq2 : (4 * q + 1) % 2 = 1 := by omega
    rw [h1, hval, Nat.mul_mod, hq1, hq2]
  have heven := mul_succ_mod_two m
  rw [Nat.ModEq, hsum_eq, heven, hodd] at hcong
  omega

lemma subpandigital_of_ofDigits {n m : ℕ} {L : List ℕ}
    (hn : 2 ≤ n) (hperm : L.Perm (List.range (n - 1)))
    (hlast : ∀ h : L ≠ [], L.getLast h ≠ 0)
    (heq : Nat.ofDigits n L = m * (m + 1)) :
    (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  have hlt : ∀ d ∈ L, d < n := by
    intro d hd
    have hmem : d ∈ List.range (n - 1) := hperm.subset hd
    rw [List.mem_range] at hmem
    omega
  rw [← heq, Nat.digits_ofDigits n hn L hlt hlast]
  exact hperm

lemma getLast_ne_zero_of_getLast?_ne_some_zero :
    ∀ {L : List ℕ}, L.getLast? ≠ some 0 → ∀ h : L ≠ [], L.getLast h ≠ 0
  | [], _, h => False.elim (h rfl)
  | [a], h0, _ => by
    simp at h0 ⊢
    exact h0
  | a :: b :: tl, h0, _ => by
    have htl : b :: tl ≠ [] := List.cons_ne_nil b tl
    change (b :: tl).getLast htl ≠ 0
    apply getLast_ne_zero_of_getLast?_ne_some_zero _ htl
    simpa using h0

lemma digits_getLast?_ne_some_zero {b : ℕ} (hb : 1 < b) :
    ∀ {x : ℕ}, x ≠ 0 → (Nat.digits b x).getLast? ≠ some 0 := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro hx
    rw [Nat.digits_eq_cons_digits_div hb hx]
    by_cases hdiv : x / b = 0
    · have hnil : Nat.digits b (x / b) = [] := Nat.digits_eq_nil_iff_eq_zero.mpr hdiv
      rw [hnil]
      have hdm := Nat.mod_add_div x b
      rw [hdiv, Nat.mul_zero, Nat.add_zero] at hdm
      have hmod : x % b ≠ 0 := by omega
      simpa using hmod
    · have hne : Nat.digits b (x / b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hdiv
      have ih_step := ih (x / b) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) hb) hdiv
      cases hcs : Nat.digits b (x / b) with
      | nil => exact False.elim (hne hcs)
      | cons c cs =>
        rw [hcs] at ih_step
        exact ih_step

lemma ofDigits_pos_of_mem_pos {n : ℕ} (hn : 0 < n) :
    ∀ {L : List ℕ} {d : ℕ}, d ∈ L → 0 < d → 0 < Nat.ofDigits n L
  | [], _, hd, _ => by simp at hd
  | a :: tl, d, hd, hpos => by
    rw [Nat.ofDigits_cons]
    rcases List.mem_cons.mp hd with rfl | hmem
    · omega
    · have ih := ofDigits_pos_of_mem_pos hn hmem hpos
      have hmul : 0 < n * Nat.ofDigits n tl := Nat.mul_pos hn ih
      omega

lemma witness_of_square_ofDigits {n : ℕ} (hn : 4 < n) {L : List ℕ}
    (hperm : L.Perm (List.range (n - 1))) (hlast : L.getLast? ≠ some 0)
    (hsq : IsSquare (4 * Nat.ofDigits n L + 1)) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  rcases hsq with ⟨s, hs⟩
  have hs_odd : s % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · have hsq_mod : (s * s) % 2 = 0 := by rw [Nat.mul_mod, h0]
      omega
    · exact h1
  let m : ℕ := s / 2
  have hs_eq : s = 2 * m + 1 := by omega
  rw [hs_eq] at hs
  have hmul : (2 * m + 1) * (2 * m + 1) = 4 * (m * (m + 1)) + 1 := by ring
  have heq : Nat.ofDigits n L = m * (m + 1) := by omega
  have h1mem : 1 ∈ L := hperm.mem_iff.mpr (by rw [List.mem_range]; omega)
  have hpos_val : 0 < Nat.ofDigits n L := ofDigits_pos_of_mem_pos (by omega) h1mem (by omega)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · rw [hm0] at heq
      omega
    · exact hmp
  exact ⟨m, hm_pos, subpandigital_of_ofDigits (by omega) hperm
    (getLast_ne_zero_of_getLast?_ne_some_zero hlast) heq⟩

lemma subpandigital_iff_square_ofDigits {n : ℕ} (hn : 4 < n) :
    (∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1))) ↔
    (∃ L : List ℕ, L.Perm (List.range (n - 1)) ∧ L.getLast? ≠ some 0 ∧
      IsSquare (4 * Nat.ofDigits n L + 1)) := by
  constructor
  · rintro ⟨m, hm, hperm⟩
    refine ⟨Nat.digits n (m * (m + 1)), hperm, ?_, ⟨2 * m + 1, ?_⟩⟩
    · have hne : m * (m + 1) ≠ 0 := by positivity
      exact digits_getLast?_ne_some_zero (by omega) hne
    · rw [Nat.ofDigits_digits n (m * (m + 1))]
      ring
  · rintro ⟨L, hperm, hlast, hsq⟩
    exact witness_of_square_ofDigits hn hperm hlast hsq

lemma exists_perm_append_of_nodup_subset :
    ∀ {R L : List ℕ}, R.Nodup → (∀ d ∈ R, d ∈ L) → ∃ T : List ℕ, L.Perm (R ++ T)
  | [], L, _, _ => ⟨L, by simp⟩
  | a :: R, L, hnodup, hsub => by
    have ha_mem : a ∈ L := hsub a List.mem_cons_self
    have hperm_a : L.Perm (a :: L.erase a) := List.perm_cons_erase ha_mem
    obtain ⟨ha_not, hR_nodup⟩ := List.nodup_cons.mp hnodup
    have hsub_erase : ∀ d ∈ R, d ∈ L.erase a := by
      intro d hd
      have hda : d ≠ a := fun h => ha_not (h ▸ hd)
      exact (List.mem_erase_of_ne hda).mpr (hsub d (List.mem_cons_of_mem a hd))
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset hR_nodup hsub_erase
    exact ⟨T, hperm_a.trans (List.Perm.cons a hT)⟩

theorem quantization_gap_no_one_miss {k x : ℕ} {L : List ℕ}
    (hk : 2 ≤ k)
    (hlen : L.length = k)
    (hle : ∀ d ∈ L, d ≤ k)
    (hzero : 0 ∈ L)
    (hx : x < k)
    (hcover : ∀ d < k, d ≠ x → d ∈ L)
    (hsum : L.sum % k = (List.range k).sum % k) :
    L.Perm (List.range k) := by
  by_cases hx0 : x = 0
  · subst hx0
    have hall : ∀ d ∈ List.range k, d ∈ L := by
      intro d hd
      rw [List.mem_range] at hd
      by_cases hd0 : d = 0
      · exact hd0 ▸ hzero
      · exact hcover d hd hd0
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset List.nodup_range hall
    have hT_len : T.length = 0 := by
      have hl := hT.length_eq
      rw [hlen, List.length_append, List.length_range] at hl
      omega
    have hT_nil : T = [] := List.eq_nil_of_length_eq_zero hT_len
    rw [hT_nil, List.append_nil] at hT
    exact hT
  · set R := (List.range k).erase x
    have hx_mem : x ∈ List.range k := List.mem_range.mpr hx
    have hR_perm : (List.range k).Perm (x :: R) := List.perm_cons_erase hx_mem
    have hxR_nodup : (x :: R).Nodup := hR_perm.nodup_iff.mp List.nodup_range
    have hR_nodup : R.Nodup := (List.nodup_cons.mp hxR_nodup).2
    have hx_not_R : x ∉ R := (List.nodup_cons.mp hxR_nodup).1
    have hR_sub : ∀ d ∈ R, d ∈ L := by
      intro d hd
      have hne : d ≠ x := fun hdx => hx_not_R (hdx ▸ hd)
      have hd_range : d ∈ List.range k := hR_perm.symm.subset (List.mem_cons_of_mem x hd)
      exact hcover d (List.mem_range.mp hd_range) hne
    obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset hR_nodup hR_sub
    have hR_len : R.length = k - 1 := by
      have hl := hR_perm.length_eq
      rw [List.length_range, List.length_cons] at hl
      omega
    have hT_len : T.length = 1 := by
      have hl := hT.length_eq
      rw [hlen, List.length_append, hR_len] at hl
      omega
    obtain ⟨y, rfl⟩ : ∃ y, T = [y] := by
      cases T with
      | nil => simp at hT_len
      | cons y tl =>
        simp at hT_len
        exact ⟨y, by rw [hT_len]⟩
    have hy_mem_L : y ∈ L := hT.symm.subset (List.mem_append_right R List.mem_cons_self)
    have hy_le : y ≤ k := hle y hy_mem_L
    have hL_sum : L.sum = y + R.sum := by
      rw [hT.sum_eq, List.sum_append, List.sum_singleton, Nat.add_comm]
    have hrange_sum : (List.range k).sum = x + R.sum := by
      rw [hR_perm.sum_eq, List.sum_cons]
    rw [hL_sum, hrange_sum] at hsum
    have hmod_yx : y ≡ x [MOD k] := Nat.ModEq.add_right_cancel' R.sum hsum
    have hy_eq_x : y = x := by
      rcases eq_or_lt_of_le hy_le with rfl | hy_lt
      · rw [Nat.ModEq, Nat.mod_self, Nat.mod_eq_of_lt hx] at hmod_yx
        omega
      · rw [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hx] at hmod_yx
        exact hmod_yx
    subst hy_eq_x
    have hmid : (R ++ y :: []).Perm (y :: (R ++ [])) := List.perm_middle
    rw [List.append_nil] at hmid
    exact hT.trans (hmid.trans hR_perm.symm)

-- Suite G1: Carry-free block digit splitting, Route A center dual coupling,
-- and odd-base exact-center zero-padding-free digit splitting

lemma digits_add_mul_pow_eq_append {b h Z H : ℕ}
    (hb : 1 < b) (hZ : Z < b ^ h) (hH : 0 < H) :
    Nat.digits b (Z + H * b ^ h) =
      Nat.digits b Z ++ List.replicate (h - (Nat.digits b Z).length) 0 ++ Nat.digits b H := by
  induction h generalizing Z with
  | zero =>
    have hZ0 : Z = 0 := by simpa using hZ
    subst hZ0
    simp
  | succ k ih =>
    have hbpos : 0 < b := by omega
    have hpow_pos : 0 < b ^ k := Nat.pow_pos hbpos
    have hHpow_pos : 0 < H * b ^ k := Nat.mul_pos hH hpow_pos
    by_cases hZ0 : Z = 0
    · subst hZ0
      have heq : 0 + H * b ^ (k + 1) = b * (H * b ^ k) := by
        rw [zero_add, pow_succ]
        ring
      have hpos : 0 < b * (H * b ^ k) := Nat.mul_pos hbpos hHpow_pos
      rw [heq, Nat.digits_def' hb hpos, Nat.mul_mod_right, Nat.mul_div_right _ hbpos]
      have hih := ih (Z := 0) hpow_pos
      rw [zero_add, Nat.digits_zero] at hih
      simp only [Nat.digits_zero, List.length_nil, Nat.sub_zero, List.nil_append] at hih ⊢
      rw [hih, List.replicate_succ, List.cons_append]
    · have hZpos : 0 < Z := Nat.pos_of_ne_zero hZ0
      have hmod_lt : Z % b < b := Nat.mod_lt Z hbpos
      have hdiv_lt : Z / b < b ^ k := by
        rw [Nat.div_lt_iff_lt_mul hbpos]
        rwa [pow_succ] at hZ
      have heq : Z + H * b ^ (k + 1) = Z % b + b * (Z / b + H * b ^ k) := by
        calc Z + H * b ^ (k + 1)
          _ = (Z % b + b * (Z / b)) + H * (b ^ k * b) := by rw [Nat.mod_add_div, pow_succ]
          _ = Z % b + b * (Z / b + H * b ^ k) := by ring
      have hpos : 0 < Z % b + b * (Z / b + H * b ^ k) :=
        Nat.add_pos_right _ (Nat.mul_pos hbpos (Nat.add_pos_right _ hHpow_pos))
      have hmod_eq : (Z % b + b * (Z / b + H * b ^ k)) % b = Z % b := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmod_lt]
      have hdiv_eq : (Z % b + b * (Z / b + H * b ^ k)) / b = Z / b + H * b ^ k := by
        rw [Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hmod_lt, zero_add]
      rw [heq, Nat.digits_def' hb hpos, hmod_eq, hdiv_eq]
      rw [ih hdiv_lt]
      rw [Nat.digits_def' hb hZpos]
      simp only [List.length_cons, Nat.succ_sub_succ_eq_sub, List.cons_append]

lemma digits_add_mul_pow_eq_append_of_ge {b h Z H : ℕ}
    (hb : 1 < b) (hZ_lo : b ^ (h - 1) ≤ Z) (hZ_hi : Z < b ^ h) (hh : 0 < h) (hH : 0 < H) :
    Nat.digits b (Z + H * b ^ h) = Nat.digits b Z ++ Nat.digits b H := by
  have hlt : b ^ (h - 1) < b ^ (Nat.digits b Z).length :=
    lt_of_le_of_lt hZ_lo (Nat.lt_base_pow_length_digits hb)
  have hlen_gt : h - 1 < (Nat.digits b Z).length := (Nat.pow_lt_pow_iff_right hb).mp hlt
  have hsub : h - (Nat.digits b Z).length = 0 := by omega
  rw [digits_add_mul_pow_eq_append hb hZ_hi hH, hsub, List.replicate_zero, List.append_nil]

lemma center_dual_coupling_decomp {b h M q c t : ℕ} {R : ℤ}
    (hcouple : ((2 * M + 1 : ℤ) * q) = (c : ℤ) * (b : ℤ) ^ h + R) :
    let H := (M * (M + 1)) / b ^ h
    let Z := (M * (M + 1)) % b ^ h
    let L := ((Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2).toNat
    (0 : ℤ) ≤ (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 →
    (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 < (b : ℤ) ^ h →
    (M + q * t) * (M + q * t + 1) = L + (H + c * t) * b ^ h ∧ L < b ^ h := by
  intro H Z L hLow_nonneg hLow_lt
  have hL_cast : (L : ℤ) = (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 :=
    Int.toNat_of_nonneg hLow_nonneg
  have hL_lt : L < b ^ h := by
    have hL_lt_int : (L : ℤ) < ((b ^ h : ℕ) : ℤ) := by
      rw [hL_cast]
      simpa using hLow_lt
    exact Int.ofNat_lt.mp hL_lt_int
  have hM_split : Z + H * b ^ h = M * (M + 1) := by
    rw [mul_comm H (b ^ h)]
    dsimp only [Z, H]
    exact Nat.mod_add_div (M * (M + 1)) (b ^ h)
  have hM_split_int : (Z : ℤ) + (H : ℤ) * (b : ℤ) ^ h = (M : ℤ) * ((M : ℤ) + 1) := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hM_split
    push_cast at hcast
    exact hcast
  have heq_int : (((M + q * t) * (M + q * t + 1) : ℕ) : ℤ) =
      ((L + (H + c * t) * b ^ h : ℕ) : ℤ) := by
    push_cast
    rw [hL_cast]
    calc ((M : ℤ) + (q : ℤ) * (t : ℤ)) * ((M : ℤ) + (q : ℤ) * (t : ℤ) + 1)
      _ = (M : ℤ) * ((M : ℤ) + 1) + ((2 * (M : ℤ) + 1) * (q : ℤ)) * (t : ℤ) +
            ((q : ℤ) * (t : ℤ)) ^ 2 := by ring
      _ = ((Z : ℤ) + (H : ℤ) * (b : ℤ) ^ h) +
            ((c : ℤ) * (b : ℤ) ^ h + R) * (t : ℤ) + ((q : ℤ) * (t : ℤ)) ^ 2 := by
            rw [← hM_split_int, hcouple]
      _ = ((Z : ℤ) + R * (t : ℤ) + ((q : ℤ) * (t : ℤ)) ^ 2) +
            ((H : ℤ) + (c : ℤ) * (t : ℤ)) * (b : ℤ) ^ h := by ring
  exact ⟨Int.ofNat.inj heq_int, hL_lt⟩

lemma center_dual_coupling_digits_split {b h M q c t : ℕ} {R : ℤ}
    (hb : 1 < b)
    (hcouple : ((2 * M + 1 : ℤ) * q) = (c : ℤ) * (b : ℤ) ^ h + R) :
    let H := (M * (M + 1)) / b ^ h
    let Z := (M * (M + 1)) % b ^ h
    let L := ((Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2).toNat
    (0 : ℤ) ≤ (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 →
    (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 < (b : ℤ) ^ h →
    0 < H + c * t →
    ((M + q * t) * (M + q * t + 1) = L + (H + c * t) * b ^ h ∧ L < b ^ h) ∧
      Nat.digits b ((M + q * t) * (M + q * t + 1)) =
        Nat.digits b L ++ List.replicate (h - (Nat.digits b L).length) 0 ++
          Nat.digits b (H + c * t) := by
  intro H Z L hLow_nonneg hLow_lt hHigh_pos
  have ⟨hdecomp, hL_lt⟩ := center_dual_coupling_decomp hcouple hLow_nonneg hLow_lt
  refine ⟨⟨hdecomp, hL_lt⟩, ?_⟩
  rw [hdecomp]
  exact digits_add_mul_pow_eq_append hb hL_lt hHigh_pos

lemma odd_base_exact_center_identities {r : ℕ} (hr : 0 < r) :
    let b := 4 * r + 1
    let h := 2 * r
    let M := (b ^ h - 1) / 2
    let Rh := (b ^ h - 1) / 4
    2 * M + 1 = b ^ h ∧ M * (M + 1) = Rh + Rh * b ^ h ∧ b ^ (h - 1) ≤ Rh := by
  intro b h M Rh
  have hb_gt : 1 < b := by dsimp only [b]; omega
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hpow_ge : 1 ≤ b ^ h := Nat.one_le_pow h b (by omega)
  have hb_mod4 : b % 4 = 1 := by dsimp only [b]; omega
  have hpow_mod4 : b ^ h % 4 = 1 := by
    rw [Nat.pow_mod, hb_mod4, one_pow]
    rfl
  have h4Rh : 4 * Rh + 1 = b ^ h := by
    dsimp only [Rh]
    omega
  have hM_eq : M = 2 * Rh := by
    dsimp only [M, Rh]
    omega
  have h2M : 2 * M + 1 = b ^ h := by omega
  have hM_mul : M * (M + 1) = Rh + Rh * b ^ h := by
    rw [← h4Rh, hM_eq]
    ring
  have hRh_lo : b ^ (h - 1) ≤ Rh := by
    have hpow_split : b ^ h = b ^ (h - 1) * b := by
      have hsub : h - 1 + 1 = h := by omega
      conv_lhs => rw [← hsub, pow_succ]
    have hprev_pos : 1 ≤ b ^ (h - 1) := Nat.one_le_pow (h - 1) b (by omega)
    have hmul_le : 4 * b ^ (h - 1) ≤ 4 * r * b ^ (h - 1) :=
      Nat.mul_le_mul_right (b ^ (h - 1)) (by omega : 4 ≤ 4 * r)
    have hpow_expand : b ^ h = 4 * r * b ^ (h - 1) + b ^ (h - 1) := by
      rw [hpow_split]
      dsimp only [b]
      ring
    omega
  exact ⟨h2M, hM_mul, hRh_lo⟩

lemma odd_base_exact_center_digits_split_add {r t : ℕ} (hr : 0 < r) :
    let b := 4 * r + 1
    let h := 2 * r
    let M := (b ^ h - 1) / 2
    let Rh := (b ^ h - 1) / 4
    Rh + t ^ 2 < b ^ h →
    Nat.digits b ((M + t) * (M + t + 1)) =
      Nat.digits b (Rh + t ^ 2) ++ Nat.digits b (Rh + t) := by
  intro b h M Rh hlo
  have ⟨h2M, hM_mul, hRh_lo⟩ := odd_base_exact_center_identities hr
  have hb_gt : 1 < b := by dsimp only [b]; omega
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hprev_pos : 0 < b ^ (h - 1) := Nat.pow_pos (by omega)
  have hZ_lo : b ^ (h - 1) ≤ Rh + t ^ 2 := le_trans hRh_lo (Nat.le_add_right Rh (t ^ 2))
  have hH_pos : 0 < Rh + t :=
    lt_of_lt_of_le hprev_pos (le_trans hRh_lo (Nat.le_add_right Rh t))
  have hdecomp : (M + t) * (M + t + 1) = (Rh + t ^ 2) + (Rh + t) * b ^ h := by
    calc (M + t) * (M + t + 1)
      _ = M * (M + 1) + (2 * M + 1) * t + t ^ 2 := by ring
      _ = (Rh + Rh * b ^ h) + b ^ h * t + t ^ 2 := by rw [hM_mul, h2M]
      _ = (Rh + t ^ 2) + (Rh + t) * b ^ h := by ring
  rw [hdecomp]
  exact digits_add_mul_pow_eq_append_of_ge hb_gt hZ_lo hlo hh_pos hH_pos

lemma odd_base_exact_center_digits_split_sub {r t : ℕ} (hr : 0 < r) :
    let b := 4 * r + 1
    let h := 2 * r
    let M := (b ^ h - 1) / 2
    let Rh := (b ^ h - 1) / 4
    t < Rh → Rh + t ^ 2 < b ^ h →
    Nat.digits b ((M - t) * (M - t + 1)) =
      Nat.digits b (Rh + t ^ 2) ++ Nat.digits b (Rh - t) := by
  intro b h M Rh ht hlo
  have ⟨h2M, hM_mul, hRh_lo⟩ := odd_base_exact_center_identities hr
  have hb_gt : 1 < b := by dsimp only [b]; omega
  have hh_pos : 0 < h := by dsimp only [h]; omega
  have hZ_lo : b ^ (h - 1) ≤ Rh + t ^ 2 := le_trans hRh_lo (Nat.le_add_right Rh (t ^ 2))
  have hM_ge : t ≤ M := by
    have hRh_le_M : Rh ≤ M := by
      dsimp only [M, Rh]
      omega
    omega
  have hdecomp : (M - t) * (M - t + 1) = (Rh + t ^ 2) + (Rh - t) * b ^ h := by
    have heq_int : (((M - t) * (M - t + 1) : ℕ) : ℤ) =
        (((Rh + t ^ 2) + (Rh - t) * b ^ h : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hM_ge, Nat.cast_sub (le_of_lt ht)]
      have h2M_int : (2 : ℤ) * (M : ℤ) + 1 = (b : ℤ) ^ h := by exact_mod_cast h2M
      have hM_mul_int : (M : ℤ) * ((M : ℤ) + 1) = (Rh : ℤ) + (Rh : ℤ) * (b : ℤ) ^ h := by
        exact_mod_cast hM_mul
      calc ((M : ℤ) - (t : ℤ)) * ((M : ℤ) - (t : ℤ) + 1)
        _ = (M : ℤ) * ((M : ℤ) + 1) - (2 * (M : ℤ) + 1) * (t : ℤ) + (t : ℤ) ^ 2 := by ring
        _ = ((Rh : ℤ) + (Rh : ℤ) * (b : ℤ) ^ h) - (b : ℤ) ^ h * (t : ℤ) + (t : ℤ) ^ 2 := by
              rw [hM_mul_int, h2M_int]
        _ = ((Rh : ℤ) + (t : ℤ) ^ 2) + ((Rh : ℤ) - (t : ℤ)) * (b : ℤ) ^ h := by ring
    exact Int.ofNat.inj heq_int
  rw [hdecomp]
  exact digits_add_mul_pow_eq_append_of_ge hb_gt hZ_lo hlo hh_pos (by omega)

lemma odd_base_exact_center_digits_split {r : ℕ} (hr : 0 < r) :
    let b := 4 * r + 1
    let h := 2 * r
    let M := (b ^ h - 1) / 2
    let Rh := (b ^ h - 1) / 4
    (2 * M + 1 = b ^ h ∧ M * (M + 1) = Rh + Rh * b ^ h ∧ b ^ (h - 1) ≤ Rh) ∧
    (∀ t : ℕ, Rh + t ^ 2 < b ^ h →
      Nat.digits b ((M + t) * (M + t + 1)) =
        Nat.digits b (Rh + t ^ 2) ++ Nat.digits b (Rh + t)) ∧
    (∀ t : ℕ, t < Rh → Rh + t ^ 2 < b ^ h →
      Nat.digits b ((M - t) * (M - t + 1)) =
        Nat.digits b (Rh + t ^ 2) ++ Nat.digits b (Rh - t)) := by
  exact ⟨odd_base_exact_center_identities hr,
    fun _ hlo => odd_base_exact_center_digits_split_add hr hlo,
    fun _ ht hlo => odd_base_exact_center_digits_split_sub hr ht hlo⟩

-- Suite G2: Tight root bounds, digitwise index coupling via getD,
-- and exact H2 2-adic / odd prime-power locking modulo b - 1

lemma subpandigital_digits_length_and_bounds {b m : ℕ}
    (hb : 4 < b) (_hm : 0 < m)
    (hperm : (Nat.digits b (m * (m + 1))).Perm (List.range (b - 1))) :
    (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b ^ (b - 2) ≤ m * (m + 1) ∧ m * (m + 1) < b ^ (b - 1) := by
  have hb1 : 1 < b := by omega
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hperm.length_eq, List.length_range]
  have hlo : b ^ (b - 2) ≤ m * (m + 1) := by
    rw [← Nat.lt_digits_length_iff hb1, hlen]
    omega
  have hhi : m * (m + 1) < b ^ (b - 1) := by
    rw [← Nat.digits_length_le_iff hb1, hlen]
  exact ⟨hlen, hlo, hhi⟩

lemma odd_base_tight_root_bounds {h m : ℕ}
    (hh : 2 ≤ h) (hm : 0 < m)
    (hperm : (Nat.digits (2 * h + 1) (m * (m + 1))).Perm (List.range (2 * h))) :
    (2 * h + 1) ^ (2 * h - 1) ≤ m * (m + 1) ∧ m < (2 * h + 1) ^ h ∧
      (2 * h + 1) ^ (h - 1) ≤ m := by
  have hperm' :
      (Nat.digits (2 * h + 1) (m * (m + 1))).Perm (List.range (2 * h + 1 - 1)) := by
    simpa using hperm
  have ⟨_, hlo0, hhi0⟩ :=
    subpandigital_digits_length_and_bounds (b := 2 * h + 1) (by omega) hm hperm'
  have hlo : (2 * h + 1) ^ (2 * h - 1) ≤ m * (m + 1) := by
    have hsub : 2 * h + 1 - 2 = 2 * h - 1 := by omega
    rwa [hsub] at hlo0
  have hhi : m * (m + 1) < (2 * h + 1) ^ (2 * h) := by
    have hsub : 2 * h + 1 - 1 = 2 * h := by omega
    rwa [hsub] at hhi0
  have hm_lt : m < (2 * h + 1) ^ h := by
    by_contra hge
    have hle : (2 * h + 1) ^ h ≤ m := Nat.le_of_not_lt hge
    have hmul : (2 * h + 1) ^ h * (2 * h + 1) ^ h ≤ m * (m + 1) :=
      Nat.mul_le_mul hle (le_trans hle (Nat.le_succ m))
    have hpow : (2 * h + 1) ^ h * (2 * h + 1) ^ h = (2 * h + 1) ^ (2 * h) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow] at hmul
    exact (not_lt_of_ge hmul) hhi
  have hm_ge : (2 * h + 1) ^ (h - 1) ≤ m := by
    by_contra hlt
    have hlt' : m < (2 * h + 1) ^ (h - 1) := Nat.lt_of_not_ge hlt
    have hmul : m * (m + 1) ≤ (2 * h + 1) ^ (h - 1) * (2 * h + 1) ^ (h - 1) :=
      Nat.mul_le_mul (Nat.le_of_lt hlt') hlt'
    have hpow : (2 * h + 1) ^ (h - 1) * (2 * h + 1) ^ (h - 1) =
        (2 * h + 1) ^ (2 * h - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hpow_lt : (2 * h + 1) ^ (2 * h - 2) < (2 * h + 1) ^ (2 * h - 1) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hpow] at hmul
    exact (not_lt_of_ge hlo) (lt_of_le_of_lt hmul hpow_lt)
  exact ⟨hlo, hm_lt, hm_ge⟩

lemma even_base_tight_root_bounds {h m : ℕ}
    (hh : 3 ≤ h) (hm : 0 < m)
    (hperm : (Nat.digits (2 * h) (m * (m + 1))).Perm (List.range (2 * h - 1))) :
    (2 * h) ^ (h - 1) ≤ m ∧ m ^ 2 < (2 * h) ^ (2 * h - 1) ∧ m < (2 * h) ^ h := by
  have ⟨_, hlo, hhi⟩ :=
    subpandigital_digits_length_and_bounds (b := 2 * h) (by omega) hm hperm
  have hm_ge : (2 * h) ^ (h - 1) ≤ m := by
    by_contra hlt
    have hlt' : m < (2 * h) ^ (h - 1) := Nat.lt_of_not_ge hlt
    have hmul_lt : m * (m + 1) < (2 * h) ^ (h - 1) * (m + 1) :=
      Nat.mul_lt_mul_of_pos_right hlt' (Nat.succ_pos m)
    have hmul_le : (2 * h) ^ (h - 1) * (m + 1) ≤ (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) :=
      Nat.mul_le_mul_left _ hlt'
    have hpow : (2 * h) ^ (h - 1) * (2 * h) ^ (h - 1) = (2 * h) ^ (2 * h - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hlt_prod : m * (m + 1) < (2 * h) ^ (2 * h - 2) := by
      rw [← hpow]
      exact lt_of_lt_of_le hmul_lt hmul_le
    exact (not_lt_of_ge hlo) hlt_prod
  have hsq_lt : m ^ 2 < (2 * h) ^ (2 * h - 1) := by
    have hsq_le : m ^ 2 ≤ m * (m + 1) := by
      rw [sq]
      exact Nat.mul_le_mul_left m (Nat.le_succ m)
    exact lt_of_le_of_lt hsq_le hhi
  have hm_lt : m < (2 * h) ^ h := by
    by_contra hge
    have hle : (2 * h) ^ h ≤ m := Nat.le_of_not_lt hge
    have hsq_ge : ((2 * h) ^ h) ^ 2 ≤ m ^ 2 := by
      rw [sq, sq]
      exact Nat.mul_le_mul hle hle
    have hpow_eq : ((2 * h) ^ h) ^ 2 = (2 * h) ^ (2 * h) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow_lt : (2 * h) ^ (2 * h - 1) < (2 * h) ^ (2 * h) :=
      Nat.pow_lt_pow_right (by omega) (by omega)
    rw [hpow_eq] at hsq_ge
    exact (not_lt_of_ge hsq_ge) (lt_trans hsq_lt hpow_lt)
  exact ⟨hm_ge, hsq_lt, hm_lt⟩

private lemma add_mul_pow_div_mod_lt {b h L K j : ℕ} (hb : 1 < b) (hj : j < h) :
    (L + K * b ^ h) / b ^ j % b = (L / b ^ j) % b := by
  have hbpos : 0 < b := by omega
  have hpow_split : b ^ h = (b ^ (h - j - 1) * b) * b ^ j := by
    have hexp : h = h - j - 1 + 1 + j := by omega
    conv_lhs => rw [hexp, pow_add, pow_succ]
  have hpow_pos : 0 < b ^ j := Nat.pow_pos hbpos
  have heq : L + K * b ^ h = L + (K * b ^ (h - j - 1) * b) * b ^ j := by
    rw [hpow_split]
    ring
  rw [heq, Nat.add_mul_div_right _ _ hpow_pos, Nat.add_mul_mod_self_right]

private lemma add_mul_pow_div_add {b h L K j : ℕ} (hb : 1 < b) (hL : L < b ^ h) :
    (L + K * b ^ h) / b ^ (h + j) = K / b ^ j := by
  have hpow_pos : 0 < b ^ h := Nat.pow_pos (by omega)
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpow_pos,
    Nat.div_eq_of_lt hL, zero_add]

lemma center_dual_coupling_getD_pair {b h M q c t : ℕ} {R : ℤ}
    (hb : 1 < b)
    (hcouple : ((2 * M + 1 : ℤ) * q) = (c : ℤ) * (b : ℤ) ^ h + R) :
    let H := (M * (M + 1)) / b ^ h
    let Z := (M * (M + 1)) % b ^ h
    let L := ((Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2).toNat
    (0 : ℤ) ≤ (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 →
    (Z : ℤ) + R * (t : ℤ) + (q * t : ℤ) ^ 2 < (b : ℤ) ^ h →
    (∀ j : ℕ, j < h →
      (Nat.digits b ((M + q * t) * (M + q * t + 1))).getD j 0 = (L / b ^ j) % b) ∧
    (∀ j : ℕ,
      (Nat.digits b ((M + q * t) * (M + q * t + 1))).getD (h + j) 0 =
        ((H + c * t) / b ^ j) % b) := by
  intro H Z L hLow_nonneg hLow_lt
  have ⟨hdecomp, hL_lt⟩ := center_dual_coupling_decomp hcouple hLow_nonneg hLow_lt
  constructor
  · intro j hj
    rw [hdecomp, Nat.getD_digits _ _ hb]
    exact add_mul_pow_div_mod_lt hb hj
  · intro j
    rw [hdecomp, Nat.getD_digits _ _ hb, add_mul_pow_div_add hb hL_lt]

private lemma mod_pow_two_of_dvd_pred_not_dvd {a x : ℕ} (ha : 1 ≤ a)
    (hdvd : 2 ^ (a - 1) ∣ x) (hndvd : ¬ (2 ^ a ∣ x)) :
    x % 2 ^ a = 2 ^ (a - 1) := by
  rcases hdvd with ⟨q, rfl⟩
  have hpow : 2 ^ a = 2 ^ (a - 1) * 2 := by
    have hsub : a - 1 + 1 = a := by omega
    conv_lhs => rw [← hsub, pow_succ]
  have hq_odd : q % 2 = 1 := by
    by_contra hne
    have hq_even : q % 2 = 0 := by omega
    apply hndvd
    refine ⟨q / 2, ?_⟩
    rw [hpow, mul_assoc]
    congr 1
    omega
  have hq_decomp : q = 2 * (q / 2) + 1 := by omega
  have hlt : 2 ^ (a - 1) < 2 ^ a := by
    have hpos : 0 < 2 ^ (a - 1) := Nat.pow_pos (by omega)
    omega
  have hx : 2 ^ (a - 1) * q = 2 ^ (a - 1) + 2 ^ a * (q / 2) := by
    calc 2 ^ (a - 1) * q = 2 ^ (a - 1) * (2 * (q / 2) + 1) :=
          congrArg (2 ^ (a - 1) * ·) hq_decomp
      _ = 2 ^ (a - 1) + (2 ^ (a - 1) * 2) * (q / 2) := by ring
      _ = 2 ^ (a - 1) + 2 ^ a * (q / 2) := by rw [← hpow]
  rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

lemma h2_two_adic_and_odd_prime_pow_lock {r m : ℕ}
    (hr : 0 < r) (_hm : 0 < m)
    (hperm : (Nat.digits (4 * r + 1) (m * (m + 1))).Perm (List.range (4 * r))) :
    m * (m + 1) % (4 * r) = 2 * r ∧
    (∀ a u : ℕ, 4 * r = 2 ^ a * u → 2 ≤ a → Odd u →
      m % 2 ^ a = 2 ^ (a - 1) ∨ (m + 1) % 2 ^ a = 2 ^ (a - 1)) ∧
    (∀ p e : ℕ, Nat.Prime p → p ≠ 2 → p ^ e ∣ 4 * r →
      p ^ e ∣ m ∨ p ^ e ∣ (m + 1)) := by
  have hmod_4r : m * (m + 1) % (4 * r) = 2 * r := by
    have hbase_mod : (4 * r + 1) % (4 * r) = 1 := by
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hmodeq : m * (m + 1) ≡ (Nat.digits (4 * r + 1) (m * (m + 1))).sum [MOD 4 * r] :=
      Nat.modEq_digits_sum (4 * r) (4 * r + 1) hbase_mod (m * (m + 1))
    have hsum_eq : (Nat.digits (4 * r + 1) (m * (m + 1))).sum = (List.range (4 * r)).sum :=
      hperm.sum_eq
    have hrange_sum : (List.range (4 * r)).sum = 2 * r + (4 * r) * (2 * r - 1) := by
      have h2 := two_mul_sum_range (4 * r)
      have h4r : 4 * r - 1 = 2 * (2 * r - 1) + 1 := by omega
      have hrhs : (4 * r) * (4 * r - 1) = 2 * (2 * r + (4 * r) * (2 * r - 1)) := by
        rw [h4r]
        ring
      omega
    have hsum_mod : (List.range (4 * r)).sum % (4 * r) = 2 * r := by
      rw [hrange_sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    change m * (m + 1) % (4 * r) = (Nat.digits (4 * r + 1) (m * (m + 1))).sum % (4 * r) at hmodeq
    rw [hmodeq, hsum_eq, hsum_mod]
  refine ⟨hmod_4r, ?_, ?_⟩
  · intro a u h4r ha hu
    rcases hu with ⟨k, rfl⟩
    have hpow : 2 ^ a = 2 * 2 ^ (a - 1) := by
      have hsub : a - 1 + 1 = a := by omega
      conv_lhs => rw [← hsub, pow_succ']
    have h2r : 2 * r = 2 ^ (a - 1) + 2 ^ a * k := by
      have h2r_mul : 2 * (2 * r) = 2 * (2 ^ (a - 1) + 2 ^ a * k) := by
        calc 2 * (2 * r) = 4 * r := by ring
          _ = 2 ^ a * (2 * k + 1) := h4r
          _ = (2 * 2 ^ (a - 1)) * (2 * k + 1) := by rw [hpow]
          _ = 2 * (2 ^ (a - 1) + (2 * 2 ^ (a - 1)) * k) := by ring
          _ = 2 * (2 ^ (a - 1) + 2 ^ a * k) := by rw [← hpow]
      omega
    have hpow_lt : 2 ^ (a - 1) < 2 ^ a := by
      have hpos : 0 < 2 ^ (a - 1) := Nat.pow_pos (by omega)
      omega
    have hmod_2a : m * (m + 1) % 2 ^ a = 2 ^ (a - 1) := by
      have hdvd4r : 2 ^ a ∣ 4 * r := ⟨2 * k + 1, h4r⟩
      rw [← Nat.mod_mod_of_dvd (m * (m + 1)) hdvd4r, hmod_4r, h2r,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hpow_lt]
    have hdvd_pred : 2 ^ (a - 1) ∣ m * (m + 1) := by
      have hdecomp : m * (m + 1) =
          m * (m + 1) % 2 ^ a + 2 ^ a * (m * (m + 1) / 2 ^ a) :=
        (Nat.mod_add_div (m * (m + 1)) (2 ^ a)).symm
      rw [hdecomp, hmod_2a, hpow]
      refine ⟨1 + 2 * (m * (m + 1) / (2 * 2 ^ (a - 1))), ?_⟩
      ring
    have hndvd_2a : ¬ (2 ^ a ∣ m * (m + 1)) := by
      intro hd
      have h0 : m * (m + 1) % 2 ^ a = 0 := Nat.mod_eq_zero_of_dvd hd
      have hpos : 0 < 2 ^ (a - 1) := Nat.pow_pos (by omega)
      omega
    by_cases hmeven : m % 2 = 0
    · left
      have hcop2 : Nat.Coprime 2 (m + 1) := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2
        omega
      have hcop : Nat.Coprime (2 ^ (a - 1)) (m + 1) := hcop2.pow_left (a - 1)
      have hdvd_m : 2 ^ (a - 1) ∣ m := hcop.dvd_of_dvd_mul_right hdvd_pred
      have hndvd_m : ¬ (2 ^ a ∣ m) := fun h => hndvd_2a (dvd_mul_of_dvd_left h (m + 1))
      exact mod_pow_two_of_dvd_pred_not_dvd (by omega) hdvd_m hndvd_m
    · right
      have hcop2 : Nat.Coprime 2 m := by
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        intro h2
        omega
      have hcop : Nat.Coprime (2 ^ (a - 1)) m := hcop2.pow_left (a - 1)
      have hdvd_m1 : 2 ^ (a - 1) ∣ m + 1 := hcop.dvd_of_dvd_mul_left hdvd_pred
      have hndvd_m1 : ¬ (2 ^ a ∣ m + 1) := fun h => hndvd_2a (dvd_mul_of_dvd_right h m)
      exact mod_pow_two_of_dvd_pred_not_dvd (by omega) hdvd_m1 hndvd_m1
  · intro p e hp hp2 hdvd4r
    have hcop_p2 : Nat.Coprime p 2 := by
      rw [hp.coprime_iff_not_dvd]
      intro hdiv
      rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with rfl | rfl
      · exact hp.ne_one rfl
      · exact hp2 rfl
    have hcop_pe2 : Nat.Coprime (p ^ e) 2 := hcop_p2.pow_left e
    have hdvd2r : p ^ e ∣ 2 * r := by
      have hmul : p ^ e ∣ 2 * (2 * r) := by
        have h4 : 2 * (2 * r) = 4 * r := by ring
        rwa [h4]
      exact hcop_pe2.dvd_of_dvd_mul_left hmul
    have hdvd_prod : p ^ e ∣ m * (m + 1) := by
      have hdecomp : m * (m + 1) =
          m * (m + 1) % (4 * r) + (4 * r) * (m * (m + 1) / (4 * r)) :=
        (Nat.mod_add_div (m * (m + 1)) (4 * r)).symm
      rw [hdecomp, hmod_4r]
      exact dvd_add hdvd2r (dvd_mul_of_dvd_left hdvd4r _)
    by_cases hpm : p ∣ m
    · left
      have hnp : ¬ (p ∣ m + 1) := by
        intro hpm1
        have h1 : p ∣ m + 1 - m := Nat.dvd_sub hpm1 hpm
        rw [Nat.add_sub_cancel_left] at h1
        exact hp.not_dvd_one h1
      have hcop : Nat.Coprime (p ^ e) (m + 1) :=
        (hp.coprime_iff_not_dvd.mpr hnp).pow_left e
      exact hcop.dvd_of_dvd_mul_right hdvd_prod
    · right
      have hcop : Nat.Coprime (p ^ e) m :=
        (hp.coprime_iff_not_dvd.mpr hpm).pow_left e
      exact hcop.dvd_of_dvd_mul_left hdvd_prod

-- Suite G3: Zero-carry strict subpandigital oblong numbers:
-- modulo 4 base locking, negative Pell equation obstruction, and Nat.digits bridge

private lemma list_sum_map_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma ofDigits_map_range (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b ((List.range n).map f) = ∑ i ∈ Finset.range n, f i * b ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Nat.ofDigits_append,
      List.length_map, List.length_range, ih, Finset.sum_range_succ]
    simp only [Nat.ofDigits_singleton]
    ring

private lemma ofDigits_lt_base_pow_length_aux {b : ℕ} (l : List ℕ)
    (hlt : ∀ d ∈ l, d < b) : Nat.ofDigits b l < b ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a < b := hlt a (List.mem_cons_self ..)
    have ht : Nat.ofDigits b t < b ^ t.length :=
      ih (fun d hd => hlt d (List.mem_cons_of_mem a hd))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ']
    calc a + b * Nat.ofDigits b t
      _ < b + b * Nat.ofDigits b t := Nat.add_lt_add_right ha _
      _ = b * (Nat.ofDigits b t + 1) := by ring
      _ ≤ b * b ^ t.length := Nat.mul_le_mul_left b ht

private lemma eval_eq_sum_range_of_coeff_zero (R : Polynomial ℕ) (n x : ℕ)
    (hdeg : ∀ j : ℕ, n ≤ j → R.coeff j = 0) :
    R.eval x = ∑ i ∈ Finset.range n, R.coeff i * x ^ i := by
  by_cases hR : R = 0
  · subst hR
    simp
  · have hlt : R.natDegree < n := by
      by_contra hge
      have hle : n ≤ R.natDegree := Nat.le_of_not_lt hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hR (hdeg R.natDegree hle)
    exact Polynomial.eval_eq_sum_range' hlt x

private lemma natDegree_mul_succ_self (P : Polynomial ℕ) (hP : P ≠ 0) :
    (P * (P + 1)).natDegree = 2 * P.natDegree := by
  have hP1 : P + 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun R : Polynomial ℕ => R.coeff 0) h0
    simp at hc
  have hdeg1 : (P + 1).natDegree = P.natDegree := by
    by_cases h0 : P.natDegree = 0
    · apply le_antisymm
      · calc (P + 1).natDegree
          _ ≤ max P.natDegree (1 : Polynomial ℕ).natDegree := Polynomial.natDegree_add_le P 1
          _ = 0 := by simp [h0]
          _ = P.natDegree := h0.symm
      · omega
    · exact Polynomial.natDegree_add_eq_left_of_natDegree_lt (by
        simp only [Polynomial.natDegree_one]
        omega)
  rw [Polynomial.natDegree_mul hP hP1, hdeg1, two_mul]

private lemma neg_pell_descent {x y : ℕ}
    (hpell : x ^ 2 + 1 = 2 * y ^ 2) (hx : 3 ≤ x) :
    ∃ x1 y1 : ℕ,
      x1 < x ∧
      x1 ^ 2 + 1 = 2 * y1 ^ 2 ∧
      x = 3 * x1 + 4 * y1 ∧
      y = 2 * x1 + 3 * y1 := by
  have h4y_lt : 4 * y < 3 * x := by
    by_contra hge
    have hle : 3 * x ≤ 4 * y := Nat.le_of_not_lt hge
    nlinarith
  have h2x_lt : 2 * x < 3 * y := by
    by_contra hge
    have hle : 3 * y ≤ 2 * x := Nat.le_of_not_lt hge
    nlinarith
  refine ⟨3 * x - 4 * y, 3 * y - 2 * x, by omega, ?_, by omega, by omega⟩
  have hx1Z : ((3 * x - 4 * y : ℕ) : ℤ) = 3 * (x : ℤ) - 4 * (y : ℤ) := by omega
  have hy1Z : ((3 * y - 2 * x : ℕ) : ℤ) = 3 * (y : ℤ) - 2 * (x : ℤ) := by omega
  have hpellZ : (x : ℤ) ^ 2 + 1 = 2 * (y : ℤ) ^ 2 := by exact_mod_cast hpell
  have hEqZ : (((3 * x - 4 * y) ^ 2 + 1 : ℕ) : ℤ) = ((2 * (3 * y - 2 * x) ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [hx1Z, hy1Z]
    linear_combination hpellZ
  exact Int.ofNat.inj hEqZ

private lemma neg_pell_class_or_ge {x y : ℕ} (hpell : x ^ 2 + 1 = 2 * y ^ 2) :
    (x = 1 ∧ y = 1) ∨ (x = 7 ∧ y = 5) ∨ (x = 41 ∧ y = 29) ∨ (x = 239 ∧ y = 169) ∨ 1393 ≤ x := by
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    by_cases hx3 : x < 3
    · rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
      · rcases Nat.eq_zero_or_pos y with rfl | hy <;> nlinarith
      · have hy1 : y = 1 := by nlinarith
        exact Or.inl ⟨rfl, hy1⟩
      · rcases (show y ≤ 1 ∨ 2 ≤ y by omega) with hy | hy <;> nlinarith
    · have hx_ge : 3 ≤ x := by omega
      rcases neg_pell_descent hpell hx_ge with ⟨x1, y1, hx1_lt, hpell1, hx_eq, hy_eq⟩
      rcases ih x1 hx1_lt hpell1 with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hbig
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

theorem zero_carry_poly_pell_obstruction
    {b : ℕ} (hb : 4 < b) (P : Polynomial ℕ) :
    let Q := P * (P + 1)
    let S := P.eval 1
    (hlead : Q.coeff (b - 2) ≠ 0) →
    (hdeg : ∀ j : ℕ, b - 2 < j → Q.coeff j = 0) →
    (hperm : ((List.range (b - 1)).map Q.coeff).Perm (List.range (b - 1))) →
    b % 4 = 2 ∧
      (2 * b - 3) ^ 2 + 1 = 2 * (2 * S + 1) ^ 2 ∧
      (b < 698 → b = 22 ∧ S = 14) := by
  intro Q S hlead hdeg hperm
  have hQdeg : Q.natDegree = b - 2 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg
    · exact Polynomial.le_natDegree_of_ne_zero hlead
  have hP0 : P ≠ 0 := by
    intro h0
    apply hlead
    simp [Q, h0]
  have hdeg_mul : 2 * P.natDegree = b - 2 := by
    rw [← natDegree_mul_succ_self P hP0]
    exact hQdeg
  have hQ_eval1 : Q.eval 1 = S * (S + 1) := by
    simp [Q, S]
  have hdeg_ge : ∀ j : ℕ, b - 1 ≤ j → Q.coeff j = 0 := by
    intro j hj
    exact hdeg j (by omega)
  have hsum_eval : ((List.range (b - 1)).map Q.coeff).sum = S * (S + 1) := by
    rw [list_sum_map_range, ← hQ_eval1, eval_eq_sum_range_of_coeff_zero Q (b - 1) 1 hdeg_ge]
    simp
  have hsum_eq : 2 * (S * (S + 1)) = (b - 1) * (b - 2) := by
    have h1 := congrArg (fun n : ℕ => 2 * n) hperm.sum_eq
    rw [hsum_eval, two_mul_sum_range (b - 1)] at h1
    have hsub : b - 1 - 1 = b - 2 := by omega
    rwa [hsub] at h1
  set d := P.natDegree
  have hb_eq : b = 2 * d + 2 := by omega
  have hprod_eq : S * (S + 1) = (2 * d + 1) * d := by
    have h1 : b - 1 = 2 * d + 1 := by omega
    have h2 : b - 2 = 2 * d := by omega
    have h3 : 2 * (S * (S + 1)) = 2 * ((2 * d + 1) * d) := by
      rw [hsum_eq, h1, h2]
      ring
    omega
  have hd_even : d % 2 = 0 := by
    have hS_even : (S * (S + 1)) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one S with hS | hS <;>
        simp [Nat.mul_mod, Nat.add_mod, hS]
    have hd_mod : ((2 * d + 1) * d) % 2 = 0 := by
      rw [← hprod_eq]
      exact hS_even
    rcases Nat.mod_two_eq_zero_or_one d with hd | hd
    · exact hd
    · simp [Nat.mul_mod, Nat.add_mod, hd] at hd_mod
  have hb_mod4 : b % 4 = 2 := by omega
  have hpell : (2 * b - 3) ^ 2 + 1 = 2 * (2 * S + 1) ^ 2 := by
    have hsumZ : (2 * ((S : ℤ) * ((S : ℤ) + 1))) = ((b : ℤ) - 1) * ((b : ℤ) - 2) := by
      have hcast := congrArg (fun n : ℕ => (n : ℤ)) hsum_eq
      push_cast [show 1 ≤ b by omega, show 2 ≤ b by omega] at hcast
      exact hcast
    have hEqZ : (((2 * b - 3) ^ 2 + 1 : ℕ) : ℤ) = ((2 * (2 * S + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast [show 3 ≤ 2 * b by omega]
      linear_combination -4 * hsumZ
    exact Int.ofNat.inj hEqZ
  have hsmall : b < 698 → b = 22 ∧ S = 14 := by
    intro hlt
    rcases neg_pell_class_or_ge hpell with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hbig
    · omega
    · omega
    · exact ⟨by omega, by omega⟩
    · omega
    · omega
  exact ⟨hb_mod4, hpell, hsmall⟩

theorem zero_carry_digits_pell_obstruction
    {b : ℕ} (hb : 4 < b) (P : Polynomial ℕ) :
    let Q := P * (P + 1)
    let m := P.eval b
    let S := P.eval 1
    (hcarry : ∀ j : ℕ, Q.coeff j < b) →
    (hdeg : ∀ j : ℕ, b - 2 < j → Q.coeff j = 0) →
    (hperm : (Nat.digits b (m * (m + 1))).Perm (List.range (b - 1))) →
    Nat.digits b (m * (m + 1)) = (List.range (b - 1)).map Q.coeff ∧
      b % 4 = 2 ∧
      (2 * b - 3) ^ 2 + 1 = 2 * (2 * S + 1) ^ 2 ∧
      (b < 698 → b = 22 ∧ S = 14) := by
  intro Q m S hcarry hdeg hperm
  have hb1 : 1 < b := by omega
  have hQ_evalb : Q.eval b = m * (m + 1) := by
    simp [Q, m]
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hperm.length_eq, List.length_range]
  have hlead : Q.coeff (b - 2) ≠ 0 := by
    intro hzero
    have hdeg2 : ∀ j : ℕ, b - 2 ≤ j → Q.coeff j = 0 := by
      intro j hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact hzero
      · exact hdeg j hlt
    have hval : m * (m + 1) = Nat.ofDigits b ((List.range (b - 2)).map Q.coeff) := by
      rw [ofDigits_map_range, ← eval_eq_sum_range_of_coeff_zero Q (b - 2) b hdeg2, hQ_evalb]
    have hlt_pow : m * (m + 1) < b ^ (b - 2) := by
      rw [hval]
      have hlt_len := ofDigits_lt_base_pow_length_aux ((List.range (b - 2)).map Q.coeff) (by
        intro d hd
        rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
        exact hcarry j)
      simpa [List.length_map, List.length_range] using hlt_len
    have hlen_le : (Nat.digits b (m * (m + 1))).length ≤ b - 2 :=
      (Nat.digits_length_le_iff hb1 (m * (m + 1))).mpr hlt_pow
    omega
  have hdeg1 : ∀ j : ℕ, b - 1 ≤ j → Q.coeff j = 0 := by
    intro j hj
    exact hdeg j (by omega)
  have hof : Nat.ofDigits b ((List.range (b - 1)).map Q.coeff) = m * (m + 1) := by
    rw [ofDigits_map_range, ← eval_eq_sum_range_of_coeff_zero Q (b - 1) b hdeg1, hQ_evalb]
  have hdigits : Nat.digits b (m * (m + 1)) = (List.range (b - 1)).map Q.coeff := by
    rw [← hof]
    apply Nat.digits_ofDigits b hb1 ((List.range (b - 1)).map Q.coeff)
    · intro d hd
      rcases List.mem_map.mp hd with ⟨j, _, rfl⟩
      exact hcarry j
    · intro hne
      have hsplit : b - 1 = (b - 2) + 1 := by omega
      have hlast :
          ((List.range (b - 1)).map Q.coeff).getLast hne = Q.coeff (b - 2) := by
        have hlist :
            (List.range (b - 1)).map Q.coeff =
              (List.range (b - 2)).map Q.coeff ++ [Q.coeff (b - 2)] := by
          rw [hsplit, List.range_succ, List.map_append, List.map_singleton]
        simp [hlist]
      rw [hlast]
      exact hlead
  have hperm_poly : ((List.range (b - 1)).map Q.coeff).Perm (List.range (b - 1)) := by
    rwa [← hdigits]
  have hmain := zero_carry_poly_pell_obstruction hb P hlead hdeg hperm_poly
  exact ⟨hdigits, hmain⟩

-- Suite D (shared helpers): exact divisibility and geometric-series identities

lemma sub_one_dvd_pow_sub_one (b e : ℕ) : b - 1 ∣ b ^ e - 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have h1 : 1 ≤ b ^ e := Nat.one_le_pow e b hb
      have hmul_le : b ≤ b * b ^ e := Nat.le_mul_of_pos_right b h1
      have hsplit : b ^ (e + 1) - 1 = b * (b ^ e - 1) + (b - 1) := by
        rw [pow_succ', Nat.mul_sub_left_distrib, Nat.mul_one]
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_right ih b) (dvd_refl _)

lemma sub_one_mul_geom_div_int {b e : ℕ} (hb : 1 < b) :
    (((b ^ e - 1) / (b - 1) : ℕ) : ℤ) * ((b : ℤ) - 1) = (b : ℤ) ^ e - 1 := by
  have hdvd : b - 1 ∣ b ^ e - 1 := sub_one_dvd_pow_sub_one b e
  have hmul : (b ^ e - 1) / (b - 1) * (b - 1) = b ^ e - 1 :=
    Nat.div_mul_cancel hdvd
  have h1 : ((((b ^ e - 1) / (b - 1) * (b - 1) : ℕ) : ℤ)) = ((b ^ e - 1 : ℕ) : ℤ) := by
    exact_mod_cast hmul
  have hb_le : 1 ≤ b := le_of_lt hb
  have hpow_le : 1 ≤ b ^ e := Nat.one_le_pow e b (by omega)
  rw [Nat.cast_mul, Nat.cast_sub hb_le, Nat.cast_sub hpow_le] at h1
  simpa using h1

lemma add_one_dvd_even_pow_sub_one (b : ℕ) :
    ∀ k : ℕ, (b + 1) ∣ (b ^ (2 * k) - 1)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨q, hq⟩ := add_one_dvd_even_pow_sub_one b k
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp [show 2 * (k + 1) ≠ 0 by omega]
    · refine ⟨b ^ 2 * q + (b - 1), ?_⟩
      have hb1 : 1 ≤ b := hb
      have hp1 : 1 ≤ b ^ (2 * k) := Nat.one_le_pow _ b hb1
      have hp2 : 1 ≤ b ^ (2 * (k + 1)) := Nat.one_le_pow _ b hb1
      zify [hb1, hp1, hp2] at hq ⊢
      have he : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [he, pow_add]
      linear_combination (b : ℤ) ^ 2 * hq

-- Suite D2: Exact Nat.digits formula and zero-forbidden-digit miss=3 theorem
-- for the unified odd-square H2 family b = (2*k + 1)^2, plus the sharp k = 2 ceiling

private lemma ofDigits_range_desc_int (b n : ℕ) :
    ((b : ℤ) - 1) ^ 2 * ((Nat.ofDigits b ((List.range n).map (fun i => n - i)) : ℕ) : ℤ) =
      (b : ℤ) ^ (n + 1) - ((n : ℤ) + 1) * (b : ℤ) + (n : ℤ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmap :
        (List.range (n + 1)).map (fun i => n + 1 - i) =
          (n + 1) :: (List.range n).map (fun i => n - i) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp [Function.comp_def]
    rw [hmap, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    calc
      ((b : ℤ) - 1) ^ 2 *
          ((n : ℤ) + 1 + (b : ℤ) * ((Nat.ofDigits b ((List.range n).map (fun i => n - i)) : ℕ) : ℤ))
          = ((b : ℤ) - 1) ^ 2 * ((n : ℤ) + 1) +
              (b : ℤ) *
                (((b : ℤ) - 1) ^ 2 *
                  ((Nat.ofDigits b ((List.range n).map (fun i => n - i)) : ℕ) : ℤ)) := by
            ring
      _ = ((b : ℤ) - 1) ^ 2 * ((n : ℤ) + 1) +
            (b : ℤ) * ((b : ℤ) ^ (n + 1) - ((n : ℤ) + 1) * (b : ℤ) + (n : ℤ)) := by
            rw [ih]
      _ = (b : ℤ) ^ (n + 1 + 1) - (((n : ℤ) + 1) + 1) * (b : ℤ) + ((n : ℤ) + 1) := by
            ring

private lemma ofDigits_range_asc_int (b a n : ℕ) :
    ((b : ℤ) - 1) ^ 2 * ((Nat.ofDigits b ((List.range n).map (fun i => a + i)) : ℕ) : ℤ) =
      (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
        ((n : ℤ) - 1) * (b : ℤ) ^ (n + 1) - (n : ℤ) * (b : ℤ) ^ n + (b : ℤ) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmap :
        (List.range (n + 1)).map (fun i => a + i) =
          (List.range n).map (fun i => a + i) ++ [a + n] := by
      rw [List.range_succ, List.map_append]
      rfl
    rw [hmap, Nat.ofDigits_append]
    have hlen : ((List.range n).map (fun i => a + i)).length = n := by
      simp
    have hsing : Nat.ofDigits b [a + n] = a + n := by
      simp
    rw [hlen, hsing]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    calc
      ((b : ℤ) - 1) ^ 2 *
          (((Nat.ofDigits b ((List.range n).map (fun i => a + i)) : ℕ) : ℤ) +
            (b : ℤ) ^ n * ((a : ℤ) + (n : ℤ)))
          = ((b : ℤ) - 1) ^ 2 *
              ((Nat.ofDigits b ((List.range n).map (fun i => a + i)) : ℕ) : ℤ) +
              ((b : ℤ) - 1) ^ 2 * (b : ℤ) ^ n * ((a : ℤ) + (n : ℤ)) := by
            ring
      _ = ((a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
            ((n : ℤ) - 1) * (b : ℤ) ^ (n + 1) - (n : ℤ) * (b : ℤ) ^ n + (b : ℤ)) +
            ((b : ℤ) - 1) ^ 2 * (b : ℤ) ^ n * ((a : ℤ) + (n : ℤ)) := by
            rw [ih]
      _ = (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ (n + 1) - 1) +
            (((n : ℤ) + 1) - 1) * (b : ℤ) ^ (n + 1 + 1) -
            ((n : ℤ) + 1) * (b : ℤ) ^ (n + 1) + (b : ℤ) := by
            ring

private lemma one_le_geom_div {b e : ℕ} (hb : 1 < b) (he : 1 ≤ e) :
    1 ≤ (b ^ e - 1) / (b - 1) := by
  have hpow : b ≤ b ^ e := by
    calc
      b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ e := Nat.pow_le_pow_right (by omega) he
  have hsub : b - 1 ≤ b ^ e - 1 := Nat.sub_le_sub_right hpow 1
  calc
    1 = (b - 1) / (b - 1) := (Nat.div_self (by omega)).symm
    _ ≤ (b ^ e - 1) / (b - 1) := Nat.div_le_div_right hsub

private lemma case0_div4 {k : ℕ} (hpar : (k / 2) % 2 = 0) :
    4 * ((7 * k ^ 2 + 5 * k) / 4) = 7 * k ^ 2 + 5 * k ∧
      4 * ((9 * k ^ 2 + 7 * k) / 4) = 9 * k ^ 2 + 7 * k := by
  have hmod : k % 4 = 0 ∨ k % 4 = 1 := by omega
  rcases hmod with h0 | h1
  · have hk : k = 4 * (k / 4) := by omega
    rw [hk]
    constructor
    · have hmul : 7 * (4 * (k / 4)) ^ 2 + 5 * (4 * (k / 4)) =
          4 * (28 * (k / 4) ^ 2 + 5 * (k / 4)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmul : 9 * (4 * (k / 4)) ^ 2 + 7 * (4 * (k / 4)) =
          4 * (36 * (k / 4) ^ 2 + 7 * (k / 4)) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  · have hk : k = 4 * (k / 4) + 1 := by omega
    rw [hk]
    constructor
    · have hmul : 7 * (4 * (k / 4) + 1) ^ 2 + 5 * (4 * (k / 4) + 1) =
          4 * (28 * (k / 4) ^ 2 + 19 * (k / 4) + 3) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmul : 9 * (4 * (k / 4) + 1) ^ 2 + 7 * (4 * (k / 4) + 1) =
          4 * (36 * (k / 4) ^ 2 + 25 * (k / 4) + 4) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma case1_div4 {k : ℕ} (hpar : (k / 2) % 2 ≠ 0) :
    4 * ((7 * k ^ 2 + 9 * k + 2) / 4) = 7 * k ^ 2 + 9 * k + 2 ∧
      4 * ((9 * k ^ 2 + 11 * k + 2) / 4) = 9 * k ^ 2 + 11 * k + 2 := by
  have hmod : k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with h2 | h3
  · have hk : k = 4 * (k / 4) + 2 := by omega
    rw [hk]
    constructor
    · have hmul : 7 * (4 * (k / 4) + 2) ^ 2 + 9 * (4 * (k / 4) + 2) + 2 =
          4 * (28 * (k / 4) ^ 2 + 37 * (k / 4) + 12) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmul : 9 * (4 * (k / 4) + 2) ^ 2 + 11 * (4 * (k / 4) + 2) + 2 =
          4 * (36 * (k / 4) ^ 2 + 47 * (k / 4) + 15) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  · have hk : k = 4 * (k / 4) + 3 := by omega
    rw [hk]
    constructor
    · have hmul : 7 * (4 * (k / 4) + 3) ^ 2 + 9 * (4 * (k / 4) + 3) + 2 =
          4 * (28 * (k / 4) ^ 2 + 51 * (k / 4) + 23) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
    · have hmul : 9 * (4 * (k / 4) + 3) ^ 2 + 11 * (4 * (k / 4) + 3) + 2 =
          4 * (36 * (k / 4) ^ 2 + 65 * (k / 4) + 29) := by ring
      rw [hmul, Nat.mul_div_cancel_left _ (by omega)]

private lemma odd_square_h2_root_bound {k : ℕ} (hk : 1 ≤ k) :
    let s := 2 * k + 1
    let b := s ^ 2
    let M := k * (k + 1)
    let h := 2 * M
    let R := (b ^ (h - 1) - 1) / (b - 1)
    k ^ 2 < s * b * R := by
  intro s b M h R
  have hb : 1 < b := by
    have : 9 ≤ b := by
      dsimp [b, s]
      nlinarith
    omega
  have hh : 4 ≤ h := by
    dsimp [h, M]
    nlinarith
  have hR : 1 ≤ R := one_le_geom_div hb (by omega)
  have hsb : k ^ 2 < s * b := by
    dsimp [b, s]
    nlinarith
  calc
    k ^ 2 < s * b := hsb
    _ = s * b * 1 := (Nat.mul_one _).symm
    _ ≤ s * b * R := Nat.mul_le_mul_left _ hR

private lemma odd_square_poly_case0 (k s b M h d0 d1 X : ℤ)
    (hs : s = 2 * k + 1) (hb : b = s ^ 2) (hM : M = k * (k + 1)) (hh : h = 2 * M)
    (hd0 : 4 * d0 = 7 * k ^ 2 + 5 * k) (hd1 : 4 * d1 = 9 * k ^ 2 + 7 * k) :
    ((b - 1) ^ 2 * (d0 + b * d1) +
        b ^ 2 * ((h + 1) * (b - 1) * (X - 1) + ((h - 2) - 1) * (b * X) - (h - 2) * X + b) +
        b ^ 2 * X * (b - 1) ^ 2 * (h + k - 1) +
        b ^ 3 * X * (b ^ 2 * X - ((h - 1) + 1) * b + (h - 1))) =
      ((s * b * (b * X - 1) + (b - 1) * (M + k)) *
        (s * b * (b * X - 1) + (b - 1) * (M + k) + (b - 1))) := by
  apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
  have hc2 : 4 * b ^ 5 = 4 * (s ^ 2 * b ^ 4) := by
    rw [hb]
    ring
  have hc1_inner :
      ((h + 1) * (b - 1) + (h - 3) * b - (h - 2)) + (b - 1) ^ 2 * (h + k - 1) +
          b * (-(h * b) + (h - 1)) =
        s * (-2 * s * b + 2 * (b - 1) * (M + k) + (b - 1)) := by
    rw [hh, hM, hb, hs]
    ring
  have hc0 :
      (b - 1) ^ 2 * (4 * d0 + b * (4 * d1)) + 4 * (b ^ 2 * (-(h + 1) * (b - 1) + b)) =
        4 * ((-s * b + (b - 1) * (M + k)) * (-s * b + (b - 1) * (M + k) + (b - 1))) := by
    rw [hd0, hd1, hh, hM, hb, hs]
    ring
  calc
    4 * ((b - 1) ^ 2 * (d0 + b * d1) +
          b ^ 2 * ((h + 1) * (b - 1) * (X - 1) + ((h - 2) - 1) * (b * X) - (h - 2) * X + b) +
          b ^ 2 * X * (b - 1) ^ 2 * (h + k - 1) +
          b ^ 3 * X * (b ^ 2 * X - ((h - 1) + 1) * b + (h - 1)))
        = (4 * b ^ 5) * X ^ 2 +
            4 * b ^ 2 * (((h + 1) * (b - 1) + (h - 3) * b - (h - 2)) +
              (b - 1) ^ 2 * (h + k - 1) + b * (-(h * b) + (h - 1))) * X +
            ((b - 1) ^ 2 * (4 * d0 + b * (4 * d1)) + 4 * (b ^ 2 * (-(h + 1) * (b - 1) + b))) := by
          ring
    _ = (4 * (s ^ 2 * b ^ 4)) * X ^ 2 +
          4 * b ^ 2 * (s * (-2 * s * b + 2 * (b - 1) * (M + k) + (b - 1))) * X +
          4 * ((-s * b + (b - 1) * (M + k)) * (-s * b + (b - 1) * (M + k) + (b - 1))) := by
          rw [hc2, hc1_inner, hc0]
    _ = 4 * ((s * b * (b * X - 1) + (b - 1) * (M + k)) *
          (s * b * (b * X - 1) + (b - 1) * (M + k) + (b - 1))) := by
          ring

private lemma odd_square_poly_case1 (k s b M h d0 d1 X : ℤ)
    (hs : s = 2 * k + 1) (hb : b = s ^ 2) (hM : M = k * (k + 1)) (hh : h = 2 * M)
    (hd0 : 4 * d0 = 7 * k ^ 2 + 9 * k + 2) (hd1 : 4 * d1 = 9 * k ^ 2 + 11 * k + 2) :
    ((b - 1) ^ 2 * (d0 + b * d1) +
        b ^ 2 * ((h + 1) * (b - 1) * (X - 1) + ((h - 2) - 1) * (b * X) - (h - 2) * X + b) +
        b ^ 2 * X * (b - 1) ^ 2 * (h - k - 2) +
        b ^ 3 * X * (b ^ 2 * X - ((h - 1) + 1) * b + (h - 1))) =
      ((s * b * (b * X - 1) - (b - 1) * k ^ 2) *
        (s * b * (b * X - 1) - (b - 1) * k ^ 2 + (b - 1))) := by
  apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
  have hc2 : 4 * b ^ 5 = 4 * (s ^ 2 * b ^ 4) := by
    rw [hb]
    ring
  have hc1_inner :
      ((h + 1) * (b - 1) + (h - 3) * b - (h - 2)) + (b - 1) ^ 2 * (h - k - 2) +
          b * (-(h * b) + (h - 1)) =
        s * (-2 * s * b - 2 * (b - 1) * k ^ 2 + (b - 1)) := by
    rw [hh, hM, hb, hs]
    ring
  have hc0 :
      (b - 1) ^ 2 * (4 * d0 + b * (4 * d1)) + 4 * (b ^ 2 * (-(h + 1) * (b - 1) + b)) =
        4 * ((-s * b - (b - 1) * k ^ 2) * (-s * b - (b - 1) * k ^ 2 + (b - 1))) := by
    rw [hd0, hd1, hh, hM, hb, hs]
    ring
  calc
    4 * ((b - 1) ^ 2 * (d0 + b * d1) +
          b ^ 2 * ((h + 1) * (b - 1) * (X - 1) + ((h - 2) - 1) * (b * X) - (h - 2) * X + b) +
          b ^ 2 * X * (b - 1) ^ 2 * (h - k - 2) +
          b ^ 3 * X * (b ^ 2 * X - ((h - 1) + 1) * b + (h - 1)))
        = (4 * b ^ 5) * X ^ 2 +
            4 * b ^ 2 * (((h + 1) * (b - 1) + (h - 3) * b - (h - 2)) +
              (b - 1) ^ 2 * (h - k - 2) + b * (-(h * b) + (h - 1))) * X +
            ((b - 1) ^ 2 * (4 * d0 + b * (4 * d1)) + 4 * (b ^ 2 * (-(h + 1) * (b - 1) + b))) := by
          ring
    _ = (4 * (s ^ 2 * b ^ 4)) * X ^ 2 +
          4 * b ^ 2 * (s * (-2 * s * b - 2 * (b - 1) * k ^ 2 + (b - 1))) * X +
          4 * ((-s * b - (b - 1) * k ^ 2) * (-s * b - (b - 1) * k ^ 2 + (b - 1))) := by
          rw [hc2, hc1_inner, hc0]
    _ = 4 * ((s * b * (b * X - 1) - (b - 1) * k ^ 2) *
          (s * b * (b * X - 1) - (b - 1) * k ^ 2 + (b - 1))) := by
          ring

private lemma odd_square_h2_ofDigits_eq {k : ℕ} (hk : 1 ≤ k) :
    let s := 2 * k + 1
    let b := s ^ 2
    let M := k * (k + 1)
    let h := 2 * M
    let R := (b ^ (h - 1) - 1) / (b - 1)
    let m := if (k / 2) % 2 = 0 then s * b * R + (M + k) else s * b * R - k ^ 2
    let d0 := if (k / 2) % 2 = 0 then (7 * k ^ 2 + 5 * k) / 4 else (7 * k ^ 2 + 9 * k + 2) / 4
    let d1 := if (k / 2) % 2 = 0 then (9 * k ^ 2 + 7 * k) / 4 else (9 * k ^ 2 + 11 * k + 2) / 4
    let dh := if (k / 2) % 2 = 0 then h + k - 1 else h - k - 2
    Nat.ofDigits b
        ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
          [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)) =
      m * (m + 1) := by
  intro s b M h R m d0 d1 dh
  have hb1 : 1 < b := by
    have : 9 ≤ b := by
      dsimp [b, s]
      nlinarith
    omega
  have hh4 : 4 ≤ h := by
    dsimp [h, M]
    nlinarith
  have hk2_lt : k ^ 2 < s * b * R := odd_square_h2_root_bound hk
  have hR_int : (R : ℤ) * ((b : ℤ) - 1) = (b : ℤ) ^ (h - 1) - 1 :=
    sub_one_mul_geom_div_int hb1
  have hof_nat :
      Nat.ofDigits b
          ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
            [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)) =
        d0 + b * d1 +
          b ^ 2 * Nat.ofDigits b ((List.range (h - 2)).map (fun i => h + 1 + i)) +
          b ^ h * dh +
          b ^ (h + 1) * Nat.ofDigits b ((List.range (h - 1)).map (fun i => h - 1 - i)) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append]
    have hlen1 : ([d0, d1] : List ℕ).length = 2 := rfl
    have hlen2 : ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i)).length = h := by
      simp
      omega
    have hlen3 :
        ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++ [dh]).length = h + 1 := by
      simp
      omega
    rw [hlen1, hlen2, hlen3]
    simp [Nat.ofDigits_cons]
  have hpow_hm1 : (b : ℤ) ^ (h - 1) = (b : ℤ) * (b : ℤ) ^ (h - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  have hpow_h : (b : ℤ) ^ h = (b : ℤ) ^ 2 * (b : ℤ) ^ (h - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow_hp1 : (b : ℤ) ^ (h + 1) = (b : ℤ) ^ 3 * (b : ℤ) ^ (h - 2) := by
    rw [← pow_add]
    congr 1
    omega
  have h_lhs :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b
            ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
              [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)) : ℕ) : ℤ) =
        ((b : ℤ) - 1) ^ 2 * ((d0 : ℤ) + (b : ℤ) * (d1 : ℤ)) +
          (b : ℤ) ^ 2 *
            (((h : ℤ) + 1) * ((b : ℤ) - 1) * ((b : ℤ) ^ (h - 2) - 1) +
              (((h : ℤ) - 2) - 1) * (b : ℤ) ^ (h - 1) -
              ((h : ℤ) - 2) * (b : ℤ) ^ (h - 2) + (b : ℤ)) +
          (b : ℤ) ^ h * ((b : ℤ) - 1) ^ 2 * (dh : ℤ) +
          (b : ℤ) ^ (h + 1) *
            ((b : ℤ) ^ h - (((h : ℤ) - 1) + 1) * (b : ℤ) + ((h : ℤ) - 1)) := by
    rw [hof_nat]
    have hasc := ofDigits_range_asc_int b (h + 1) (h - 2)
    have hdesc := ofDigits_range_desc_int b (h - 1)
    have he1 : (h - 2) + 1 = h - 1 := by omega
    have he2 : (h - 1) + 1 = h := by omega
    rw [he1] at hasc
    rw [he2] at hdesc
    have hcast2 : ((h - 2 : ℕ) : ℤ) = (h : ℤ) - 2 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hcast1 : ((h - 1 : ℕ) : ℤ) = (h : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast2] at hasc
    rw [hcast1] at hdesc
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    calc
      ((b : ℤ) - 1) ^ 2 *
          ((d0 : ℤ) + (b : ℤ) * (d1 : ℤ) +
            (b : ℤ) ^ 2 *
              ((Nat.ofDigits b ((List.range (h - 2)).map (fun i => h + 1 + i)) : ℕ) : ℤ) +
            (b : ℤ) ^ h * (dh : ℤ) +
            (b : ℤ) ^ (h + 1) *
              ((Nat.ofDigits b ((List.range (h - 1)).map (fun i => h - 1 - i)) : ℕ) : ℤ))
          = ((b : ℤ) - 1) ^ 2 * ((d0 : ℤ) + (b : ℤ) * (d1 : ℤ)) +
              (b : ℤ) ^ 2 *
                (((b : ℤ) - 1) ^ 2 *
                  ((Nat.ofDigits b ((List.range (h - 2)).map (fun i => h + 1 + i)) : ℕ) : ℤ)) +
              (b : ℤ) ^ h * ((b : ℤ) - 1) ^ 2 * (dh : ℤ) +
              (b : ℤ) ^ (h + 1) *
                (((b : ℤ) - 1) ^ 2 *
                  ((Nat.ofDigits b ((List.range (h - 1)).map (fun i => h - 1 - i)) : ℕ) : ℤ)) := by
            ring
      _ = _ := by
            rw [hasc, hdesc]
            push_cast
            ring
  have hs_z : (s : ℤ) = 2 * (k : ℤ) + 1 := by simp [s]
  have hb_z : (b : ℤ) = (s : ℤ) ^ 2 := by simp [b]
  have hM_z : (M : ℤ) = (k : ℤ) * ((k : ℤ) + 1) := by simp [M]
  have hh_z : (h : ℤ) = 2 * (M : ℤ) := by simp [h]
  have hb_ne : ((b : ℤ) - 1) ^ 2 ≠ 0 := by
    have : (1 : ℤ) < (b : ℤ) := by exact_mod_cast hb1
    nlinarith
  suffices hz :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b
            ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
              [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)) : ℕ) : ℤ) =
        ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) by
    exact Int.ofNat.inj (mul_left_cancel₀ hb_ne hz)
  have h_rhs_factor :
      ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
        (((b : ℤ) - 1) * (m : ℤ)) * ((((b : ℤ) - 1) * (m : ℤ)) + ((b : ℤ) - 1)) := by
    push_cast
    ring
  rw [h_lhs, h_rhs_factor]
  by_cases hpar : (k / 2) % 2 = 0
  · have hm_int :
        ((b : ℤ) - 1) * (m : ℤ) =
          (s : ℤ) * (b : ℤ) * ((b : ℤ) ^ (h - 1) - 1) +
            ((b : ℤ) - 1) * ((M : ℤ) + (k : ℤ)) := by
      have hm_def : m = s * b * R + (M + k) := if_pos hpar
      rw [hm_def]
      push_cast
      calc
        ((b : ℤ) - 1) * ((s : ℤ) * (b : ℤ) * (R : ℤ) + ((M : ℤ) + (k : ℤ)))
            = (s : ℤ) * (b : ℤ) * ((R : ℤ) * ((b : ℤ) - 1)) +
                ((b : ℤ) - 1) * ((M : ℤ) + (k : ℤ)) := by
              ring
        _ = (s : ℤ) * (b : ℤ) * ((b : ℤ) ^ (h - 1) - 1) +
              ((b : ℤ) - 1) * ((M : ℤ) + (k : ℤ)) := by
              rw [hR_int]
    have ⟨hd0_nat, hd1_nat⟩ := case0_div4 hpar
    have hd0_int : 4 * (d0 : ℤ) = 7 * (k : ℤ) ^ 2 + 5 * (k : ℤ) := by
      have hdef : d0 = (7 * k ^ 2 + 5 * k) / 4 := if_pos hpar
      rw [hdef]
      exact_mod_cast hd0_nat
    have hd1_int : 4 * (d1 : ℤ) = 9 * (k : ℤ) ^ 2 + 7 * (k : ℤ) := by
      have hdef : d1 = (9 * k ^ 2 + 7 * k) / 4 := if_pos hpar
      rw [hdef]
      exact_mod_cast hd1_nat
    have hdh_int : (dh : ℤ) = (h : ℤ) + (k : ℤ) - 1 := by
      have hdef : dh = h + k - 1 := if_pos hpar
      have hle : 1 ≤ h + k := le_trans (by norm_num : 1 ≤ 4) (le_trans hh4 (Nat.le_add_right h k))
      rw [hdef, Nat.cast_sub hle]
      push_cast
      ring
    rw [hm_int, hdh_int, hpow_hm1, hpow_h, hpow_hp1]
    exact odd_square_poly_case0 (k : ℤ) (s : ℤ) (b : ℤ) (M : ℤ) (h : ℤ) (d0 : ℤ) (d1 : ℤ)
      ((b : ℤ) ^ (h - 2)) hs_z hb_z hM_z hh_z hd0_int hd1_int
  · have hm_int :
        ((b : ℤ) - 1) * (m : ℤ) =
          (s : ℤ) * (b : ℤ) * ((b : ℤ) ^ (h - 1) - 1) -
            ((b : ℤ) - 1) * (k : ℤ) ^ 2 := by
      have hm_def : m = s * b * R - k ^ 2 := if_neg hpar
      rw [hm_def, Nat.cast_sub (le_of_lt hk2_lt)]
      push_cast
      calc
        ((b : ℤ) - 1) * ((s : ℤ) * (b : ℤ) * (R : ℤ) - (k : ℤ) ^ 2)
            = (s : ℤ) * (b : ℤ) * ((R : ℤ) * ((b : ℤ) - 1)) -
                ((b : ℤ) - 1) * (k : ℤ) ^ 2 := by
              ring
        _ = (s : ℤ) * (b : ℤ) * ((b : ℤ) ^ (h - 1) - 1) -
              ((b : ℤ) - 1) * (k : ℤ) ^ 2 := by
              rw [hR_int]
    have ⟨hd0_nat, hd1_nat⟩ := case1_div4 hpar
    have hd0_int : 4 * (d0 : ℤ) = 7 * (k : ℤ) ^ 2 + 9 * (k : ℤ) + 2 := by
      have hdef : d0 = (7 * k ^ 2 + 9 * k + 2) / 4 := if_neg hpar
      rw [hdef]
      exact_mod_cast hd0_nat
    have hd1_int : 4 * (d1 : ℤ) = 9 * (k : ℤ) ^ 2 + 11 * (k : ℤ) + 2 := by
      have hdef : d1 = (9 * k ^ 2 + 11 * k + 2) / 4 := if_neg hpar
      rw [hdef]
      exact_mod_cast hd1_nat
    have hk2_le_h : k + 2 ≤ h := by
      dsimp [h, M]
      nlinarith
    have hdh_int : (dh : ℤ) = (h : ℤ) - (k : ℤ) - 2 := by
      have hdef : dh = h - k - 2 := if_neg hpar
      have hle1 : k ≤ h := le_trans (Nat.le_add_right k 2) hk2_le_h
      have hle2 : 2 ≤ h - k := Nat.le_sub_of_add_le (by simpa [Nat.add_comm] using hk2_le_h)
      rw [hdef, Nat.cast_sub hle2, Nat.cast_sub hle1]
      push_cast
      ring
    rw [hm_int, hdh_int, hpow_hm1, hpow_h, hpow_hp1]
    exact odd_square_poly_case1 (k : ℤ) (s : ℤ) (b : ℤ) (M : ℤ) (h : ℤ) (d0 : ℤ) (d1 : ℤ)
      ((b : ℤ) ^ (h - 2)) hs_z hb_z hM_z hh_z hd0_int hd1_int

theorem odd_square_h2_unified_exact_digits {k : ℕ} (hk : 1 ≤ k) :
    let s := 2 * k + 1
    let b := s ^ 2
    let M := k * (k + 1)
    let h := 2 * M
    let R := (b ^ (h - 1) - 1) / (b - 1)
    let m := if (k / 2) % 2 = 0 then s * b * R + (M + k) else s * b * R - k ^ 2
    let d0 := if (k / 2) % 2 = 0 then (7 * k ^ 2 + 5 * k) / 4 else (7 * k ^ 2 + 9 * k + 2) / 4
    let d1 := if (k / 2) % 2 = 0 then (9 * k ^ 2 + 7 * k) / 4 else (9 * k ^ 2 + 11 * k + 2) / 4
    let dh := if (k / 2) % 2 = 0 then h + k - 1 else h - k - 2
    Nat.digits b (m * (m + 1)) =
      [d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
        [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i) := by
  intro s b M h R m d0 d1 dh
  have hof := odd_square_h2_ofDigits_eq hk
  dsimp only at hof
  rw [← hof]
  have hb1 : 1 < b := by
    have : 9 ≤ b := by
      dsimp [b, s]
      nlinarith
    omega
  have hb_eq : b = 2 * h + 1 := by
    dsimp [b, s, h, M]
    ring
  have hh4 : 4 ≤ h := by
    dsimp [h, M]
    nlinarith
  have hd0_lt : d0 < b := by
    dsimp [d0]
    split_ifs
    · have : 7 * k ^ 2 + 5 * k < 4 * b := by
        dsimp [b, s]
        nlinarith
      omega
    · have : 7 * k ^ 2 + 9 * k + 2 < 4 * b := by
        dsimp [b, s]
        nlinarith
      omega
  have hd1_lt : d1 < b := by
    dsimp [d1]
    split_ifs
    · have : 9 * k ^ 2 + 7 * k < 4 * b := by
        dsimp [b, s]
        nlinarith
      omega
    · have : 9 * k ^ 2 + 11 * k + 2 < 4 * b := by
        dsimp [b, s]
        nlinarith
      omega
  have hdh_lt : dh < b := by
    dsimp [dh]
    split_ifs
    · have : h + k < b := by
        dsimp [b, s, h, M]
        nlinarith
      omega
    · omega
  apply Nat.digits_ofDigits b hb1
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (((rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩
    · exact hd0_lt
    · exact hd1_lt
    · omega
    · exact hdh_lt
    · omega
  · intro hne
    have hdesc_split :
        (List.range (h - 1)).map (fun i => h - 1 - i) =
          (List.range (h - 2)).map (fun i => h - 1 - i) ++ [1] := by
      have hrange : List.range (h - 1) = List.range (h - 2) ++ [h - 2] := by
        have he : h - 1 = (h - 2) + 1 := by omega
        rw [he, List.range_succ]
      rw [hrange, List.map_append]
      simp only [List.map_cons, List.map_nil]
      have h1 : h - 1 - (h - 2) = 1 := by omega
      rw [h1]
    have hL_split :
        ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
          [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)) =
        ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
          [dh] ++ (List.range (h - 2)).map (fun i => h - 1 - i)) ++ [1] := by
      rw [hdesc_split]
      simp only [List.append_assoc]
    have hlast :
        ([d0, d1] ++ (List.range (h - 2)).map (fun i => h + 1 + i) ++
          [dh] ++ (List.range (h - 1)).map (fun i => h - 1 - i)).getLast hne = 1 := by
      simp only [hL_split, List.getLast_append_singleton]
    rw [hlast]
    omega

theorem odd_square_h2_unified_miss3_forb0 {k : ℕ} (hk : 3 ≤ k) :
    let s := 2 * k + 1
    let b := s ^ 2
    let M := k * (k + 1)
    let h := 2 * M
    let R := (b ^ (h - 1) - 1) / (b - 1)
    let m := if (k / 2) % 2 = 0 then s * b * R + (M + k) else s * b * R - k ^ 2
    0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      (∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔
        d < b - 1 ∧ d ≠ 0 ∧ d ≠ h ∧ d ≠ b - 2) ∧
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {0, h, b - 2} ∧
      (Nat.digits b (m * (m + 1))).toFinset.card = b - 4 := by
  intro s b M h R m
  have hk1 : 1 ≤ k := by omega
  have hdig := odd_square_h2_unified_exact_digits hk1
  dsimp only at hdig
  set d0 := if (k / 2) % 2 = 0 then (7 * k ^ 2 + 5 * k) / 4 else (7 * k ^ 2 + 9 * k + 2) / 4
  set d1 := if (k / 2) % 2 = 0 then (9 * k ^ 2 + 7 * k) / 4 else (9 * k ^ 2 + 11 * k + 2) / 4
  set dh := if (k / 2) % 2 = 0 then h + k - 1 else h - k - 2
  have hb_eq : b = 2 * h + 1 := by
    dsimp [b, s, h, M]
    ring
  have hh4 : 4 ≤ h := by
    dsimp [h, M]
    nlinarith
  have hm_pos : 0 < m := by
    have hlt : k ^ 2 < s * b * R := odd_square_h2_root_bound hk1
    dsimp [m]
    split_ifs <;> omega
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hdig]
    simp
    omega
  have hd0_ok : d0 < b - 1 ∧ d0 ≠ 0 ∧ d0 ≠ h ∧ d0 ≠ b - 2 := by
    by_cases hpar : (k / 2) % 2 = 0
    · have ⟨h4, _⟩ := case0_div4 hpar
      have hdef : d0 = (7 * k ^ 2 + 5 * k) / 4 := if_pos hpar
      rw [hdef]
      have hlo : 0 < 7 * k ^ 2 + 5 * k := by nlinarith
      have hhi : 7 * k ^ 2 + 5 * k < 4 * h := by
        dsimp [h, M]
        nlinarith
      omega
    · have ⟨h4, _⟩ := case1_div4 hpar
      have hdef : d0 = (7 * k ^ 2 + 9 * k + 2) / 4 := if_neg hpar
      rw [hdef]
      have hlo : 0 < 7 * k ^ 2 + 9 * k + 2 := by nlinarith
      have hhi : 7 * k ^ 2 + 9 * k + 2 < 4 * h := by
        dsimp [h, M]
        nlinarith
      omega
  have hd1_ok : d1 < b - 1 ∧ d1 ≠ 0 ∧ d1 ≠ h ∧ d1 ≠ b - 2 := by
    by_cases hpar : (k / 2) % 2 = 0
    · have ⟨_, h4⟩ := case0_div4 hpar
      have hdef : d1 = (9 * k ^ 2 + 7 * k) / 4 := if_pos hpar
      rw [hdef]
      have hlo : 4 * h < 9 * k ^ 2 + 7 * k := by
        dsimp [h, M]
        nlinarith
      have hhi : 9 * k ^ 2 + 7 * k < 4 * (b - 2) := by
        have : 9 * k ^ 2 + 7 * k + 4 < 4 * (2 * h) := by
          dsimp [h, M]
          nlinarith
        omega
      omega
    · have ⟨_, h4⟩ := case1_div4 hpar
      have hdef : d1 = (9 * k ^ 2 + 11 * k + 2) / 4 := if_neg hpar
      rw [hdef]
      have hlo : 4 * h < 9 * k ^ 2 + 11 * k + 2 := by
        dsimp [h, M]
        nlinarith
      have hhi : 9 * k ^ 2 + 11 * k + 2 < 4 * (b - 2) := by
        have : 9 * k ^ 2 + 11 * k + 2 + 4 < 4 * (2 * h) := by
          dsimp [h, M]
          nlinarith
        omega
      omega
  have hdh_ok : dh < b - 1 ∧ dh ≠ 0 ∧ dh ≠ h ∧ dh ≠ b - 2 := by
    by_cases hpar : (k / 2) % 2 = 0
    · have hdef : dh = h + k - 1 := if_pos hpar
      rw [hdef]
      have hk_lt : k < h := by
        dsimp [h, M]
        nlinarith
      omega
    · have hdef : dh = h - k - 2 := if_neg hpar
      rw [hdef]
      have hk_lt : k + 2 < h := by
        dsimp [h, M]
        nlinarith
      omega
  have hmem : ∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔
      d < b - 1 ∧ d ≠ 0 ∧ d ≠ h ∧ d ≠ b - 2 := by
    intro d
    rw [hdig]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range]
    constructor
    · intro hd
      rcases hd with (((rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩
      · exact hd0_ok
      · exact hd1_ok
      · omega
      · exact hdh_ok
      · omega
    · rintro ⟨hlt, h0, hh, hbm2⟩
      by_cases hlt_h : d < h
      · right
        refine ⟨h - 1 - d, by omega, by omega⟩
      · left
        left
        right
        refine ⟨d - (h + 1), by omega, by omega⟩
  have hforb : b - 1 ∉ Nat.digits b (m * (m + 1)) := by
    intro hm'
    have ⟨hlt, _, _, _⟩ := (hmem (b - 1)).mp hm'
    omega
  have hfinset :
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {0, h, b - 2} := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hmem, not_or]
  have hcard : (Nat.digits b (m * (m + 1))).toFinset.card = b - 4 := by
    rw [hfinset]
    have hsub : ({0, h, b - 2} : Finset ℕ) ⊆ Finset.range (b - 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      rcases hx with rfl | rfl | rfl <;> omega
    have hcard_miss : ({0, h, b - 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range, hcard_miss] at hsum
    omega
  exact ⟨hm_pos, hlen, hforb, hmem, hfinset, hcard⟩

theorem odd_square_h2_unified_k2_sharp_ceiling :
    let R := (25 ^ 11 - 1) / 24
    let m := 5 * 25 * R - 4
    0 < m ∧
      (Nat.digits 25 (m * (m + 1))).length = 24 ∧
      24 ∉ Nat.digits 25 (m * (m + 1)) ∧
      (∀ d : ℕ, d ∈ Nat.digits 25 (m * (m + 1)) ↔ d < 24 ∧ d ≠ 0 ∧ d ≠ 23) ∧
      (Nat.digits 25 (m * (m + 1))).toFinset = (Finset.range 24) \ {0, 23} ∧
      (Nat.digits 25 (m * (m + 1))).toFinset.card = 22 := by
  intro R m
  have hspec := odd_square_h2_unified_exact_digits (k := 2) (by omega)
  have hlt := odd_square_h2_root_bound (k := 2) (by omega)
  have hdig :
      Nat.digits 25 (m * (m + 1)) =
        [12, 15] ++ (List.range 10).map (fun i => 13 + i) ++
          [8] ++ (List.range 11).map (fun i => 11 - i) := by
    dsimp only at hspec
    simpa only [show 2 * 2 + 1 = 5 by omega,
      show 5 ^ 2 = 25 by omega,
      show 2 * (2 + 1) = 6 by omega,
      show 2 * 6 = 12 by omega,
      show 12 - 1 = 11 by omega,
      show 12 - 2 = 10 by omega,
      show 25 - 1 = 24 by omega,
      show (2 / 2) % 2 = 1 by omega,
      show (1 : ℕ) ≠ 0 by omega,
      ite_false,
      show 2 ^ 2 = 4 by omega,
      show (7 * 4 + 9 * 2 + 2) / 4 = 12 by omega,
      show (9 * 4 + 11 * 2 + 2) / 4 = 15 by omega,
      show 12 - 2 - 2 = 8 by omega,
      show 12 + 1 = 13 by omega] using hspec
  have hm_pos : 0 < m := by
    dsimp only at hlt
    have h4 : 4 < 5 * 25 * R := by
      simpa only [show 2 * 2 + 1 = 5 by omega,
        show 5 ^ 2 = 25 by omega,
        show 2 * (2 + 1) = 6 by omega,
        show 2 * 6 = 12 by omega,
        show 12 - 1 = 11 by omega,
        show 25 - 1 = 24 by omega,
        show 2 ^ 2 = 4 by omega] using hlt
    dsimp [m]
    omega
  have hlen : (Nat.digits 25 (m * (m + 1))).length = 24 := by
    rw [hdig]
    simp
  have hmem : ∀ d : ℕ, d ∈ Nat.digits 25 (m * (m + 1)) ↔ d < 24 ∧ d ≠ 0 ∧ d ≠ 23 := by
    intro d
    rw [hdig]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range]
    constructor
    · intro hd
      rcases hd with (((rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩ <;> omega
    · rintro ⟨hlt24, h0, h23⟩
      by_cases h12 : d = 12
      · left; left; left; left; exact h12
      · by_cases hlt12 : d < 12
        · right
          refine ⟨11 - d, by omega, by omega⟩
        · left; left; right
          refine ⟨d - 13, by omega, by omega⟩
  have hforb : 24 ∉ Nat.digits 25 (m * (m + 1)) := by
    intro hm'
    have ⟨hlt24, _, _⟩ := (hmem 24).mp hm'
    omega
  have hfinset :
      (Nat.digits 25 (m * (m + 1))).toFinset = (Finset.range 24) \ {0, 23} := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hmem, not_or]
  have hcard : (Nat.digits 25 (m * (m + 1))).toFinset.card = 22 := by
    rw [hfinset]
    have hsub : ({0, 23} : Finset ℕ) ⊆ Finset.range 24 := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      rcases hx with rfl | rfl <;> omega
    have hcard_miss : ({0, 23} : Finset ℕ).card = 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
      simp
    have hsum := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range, hcard_miss] at hsum
    exact Nat.add_right_cancel (hsum.trans (by rfl : 24 = 22 + 2))
  exact ⟨hm_pos, hlen, hforb, hmem, hfinset, hcard⟩

-- Suite D3: Sharp ceiling exact Nat.digits formulas and zero-forbidden-digit
-- miss=2 theorems covering 100% of even bases b >= 8 and admissible even bases b >= 6

private lemma ofDigits_ap_asc_int (b a d n : ℕ) :
    ((b : ℤ) - 1) ^ 2 *
        ((Nat.ofDigits b ((List.range n).map (fun i => a + d * i)) : ℕ) : ℤ) =
      (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
        (d : ℤ) * (((n : ℤ) - 1) * (b : ℤ) ^ (n + 1) - (n : ℤ) * (b : ℤ) ^ n + (b : ℤ)) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmap :
        (List.range (n + 1)).map (fun i => a + d * i) =
          (List.range n).map (fun i => a + d * i) ++ [a + d * n] := by
      rw [List.range_succ, List.map_append]
      rfl
    rw [hmap, Nat.ofDigits_append]
    have hlen : ((List.range n).map (fun i => a + d * i)).length = n := by
      simp
    have hsing : Nat.ofDigits b [a + d * n] = a + d * n := by
      simp
    rw [hlen, hsing]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    calc
      ((b : ℤ) - 1) ^ 2 *
          (((Nat.ofDigits b ((List.range n).map (fun i => a + d * i)) : ℕ) : ℤ) +
            (b : ℤ) ^ n * ((a : ℤ) + (d : ℤ) * (n : ℤ)))
          = ((b : ℤ) - 1) ^ 2 *
              ((Nat.ofDigits b ((List.range n).map (fun i => a + d * i)) : ℕ) : ℤ) +
              ((b : ℤ) - 1) ^ 2 * (b : ℤ) ^ n * ((a : ℤ) + (d : ℤ) * (n : ℤ)) := by
            ring
      _ = ((a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
            (d : ℤ) * (((n : ℤ) - 1) * (b : ℤ) ^ (n + 1) - (n : ℤ) * (b : ℤ) ^ n + (b : ℤ))) +
            ((b : ℤ) - 1) ^ 2 * (b : ℤ) ^ n * ((a : ℤ) + (d : ℤ) * (n : ℤ)) := by
            rw [ih]
      _ = (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ (n + 1) - 1) +
            (d : ℤ) * ((((n : ℤ) + 1) - 1) * (b : ℤ) ^ (n + 1 + 1) -
              ((n : ℤ) + 1) * (b : ℤ) ^ (n + 1) + (b : ℤ)) := by
            ring

private lemma ofDigits_ap_desc_int (b a d n : ℕ) :
    ((b : ℤ) - 1) ^ 2 *
        ((Nat.ofDigits b ((List.range n).map (fun i => a + d * (n - 1 - i))) : ℕ) : ℤ) =
      (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
        (d : ℤ) * ((b : ℤ) ^ n - (n : ℤ) * (b : ℤ) + (n : ℤ) - 1) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hmap :
        (List.range (n + 1)).map (fun i => a + d * (n + 1 - 1 - i)) =
          (a + d * n) :: (List.range n).map (fun i => a + d * (n - 1 - i)) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro i _
      have hsub : n - (i + 1) = n - 1 - i := by omega
      rw [hsub]
    rw [hmap, Nat.ofDigits_cons]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    calc
      ((b : ℤ) - 1) ^ 2 *
          ((a : ℤ) + (d : ℤ) * (n : ℤ) +
            (b : ℤ) *
              ((Nat.ofDigits b ((List.range n).map (fun i => a + d * (n - 1 - i))) : ℕ) : ℤ))
          = ((b : ℤ) - 1) ^ 2 * ((a : ℤ) + (d : ℤ) * (n : ℤ)) +
              (b : ℤ) *
                (((b : ℤ) - 1) ^ 2 *
                  ((Nat.ofDigits b ((List.range n).map (fun i => a + d * (n - 1 - i))) : ℕ) : ℤ)) := by
            ring
      _ = ((b : ℤ) - 1) ^ 2 * ((a : ℤ) + (d : ℤ) * (n : ℤ)) +
            (b : ℤ) *
              ((a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ n - 1) +
                (d : ℤ) * ((b : ℤ) ^ n - (n : ℤ) * (b : ℤ) + (n : ℤ) - 1)) := by
            rw [ih]
      _ = (a : ℤ) * ((b : ℤ) - 1) * ((b : ℤ) ^ (n + 1) - 1) +
            (d : ℤ) * ((b : ℤ) ^ (n + 1) - ((n : ℤ) + 1) * (b : ℤ) + ((n : ℤ) + 1) - 1) := by
            ring

private lemma length_flatMap_pair (f g : ℕ → ℕ) (n : ℕ) :
    ((List.range n).flatMap (fun i => [f i, g i])).length = 2 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp
    omega

private lemma ofDigits_flatMap_pair (b : ℕ) (f g : ℕ → ℕ) (n : ℕ) :
    Nat.ofDigits b ((List.range n).flatMap (fun i => [f i, g i])) =
      Nat.ofDigits (b ^ 2) ((List.range n).map f) +
        b * Nat.ofDigits (b ^ 2) ((List.range n).map g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, Nat.ofDigits_append, length_flatMap_pair, ih]
    rw [List.map_append, List.map_append, Nat.ofDigits_append, Nat.ofDigits_append]
    simp only [List.length_map, List.length_range, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_cons, List.map_nil, Nat.ofDigits_cons, Nat.ofDigits_nil,
      mul_zero, add_zero]
    rw [← pow_mul]
    ring

private lemma add_one_mul_alt_geom_div_int {b k : ℕ} (hb : 1 ≤ b) :
    (((b ^ (2 * k) - 1) / (b + 1) : ℕ) : ℤ) * ((b : ℤ) + 1) = (b : ℤ) ^ (2 * k) - 1 := by
  have hdvd : b + 1 ∣ b ^ (2 * k) - 1 := add_one_dvd_even_pow_sub_one b k
  have hmul : (b ^ (2 * k) - 1) / (b + 1) * (b + 1) = b ^ (2 * k) - 1 :=
    Nat.div_mul_cancel hdvd
  have h1 : (((b ^ (2 * k) - 1) / (b + 1) * (b + 1) : ℕ) : ℤ) = ((b ^ (2 * k) - 1 : ℕ) : ℤ) := by
    exact_mod_cast hmul
  have hpow_le : 1 ≤ b ^ (2 * k) := Nat.one_le_pow (2 * k) b hb
  rw [Nat.cast_mul, Nat.cast_sub hpow_le] at h1
  simpa using h1

private lemma card_range_sdiff_pair {N a c : ℕ} (ha : a < N) (hc : c < N) (hne : a ≠ c) :
    ((Finset.range N) \ ({a, c} : Finset ℕ)).card = N - 2 := by
  have hsub : ({a, c} : Finset ℕ) ⊆ Finset.range N := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    rcases hx with rfl | rfl <;> omega
  have hcard_pair : ({a, c} : Finset ℕ).card = 2 := by
    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
    simp [hne]
  have hsum := Finset.card_sdiff_add_card_eq_card hsub
  rw [Finset.card_range, hcard_pair] at hsum
  omega

-- ============================================================================
-- Family 1: b = 4 * r (r >= 3)
-- ============================================================================

private lemma family1_poly (b X : ℤ) :
    b * (2 * (b - 1) * (b * X - 1) + (b - 12) * (b ^ 2 * X) - (b - 8) * (b * X) + 4 * b) +
      (b - 1) ^ 2 * (b ^ 2 * X) * ((b - 5) + 2 * b) +
      b ^ 4 * X * (7 * (b - 1) * (X - 1) + (b - 16) * (b * X) - (b - 12) * X + 4 * b) +
      (b - 1) ^ 2 * (b ^ 4 * X ^ 2) * ((b - 4) + b * ((b - 2) + b * (b - 3))) +
      b ^ 7 * X ^ 2 * (9 * (b - 1) * (X - 1) + 4 * X - (b - 12) * b + (b - 12) - 4) +
      (b - 1) ^ 2 * (b ^ 7 * X ^ 3) * (3 + b * (b - 3)) +
      b ^ 9 * X ^ 3 * (4 * (b - 1) * (b * X - 1) + 4 * (b * X) - (b - 8) * b + (b - 8) - 4) +
      (b - 1) ^ 2 * (b ^ 10 * X ^ 4) =
    (b ^ 6 * X ^ 2 + b ^ 5 * X ^ 2 + b ^ 3 * X - b ^ 2 * X - 2 * b) *
      (b ^ 6 * X ^ 2 + b ^ 5 * X ^ 2 + b ^ 3 * X - b ^ 2 * X - 2 * b + (b - 1)) := by
  ring

private lemma family1_ofDigits_eq {r : ℕ} (hr : 3 ≤ r) :
    let b := 4 * r
    let R := (b ^ (2 * r - 2) - 1) / (b - 1)
    let m := b ^ (2 * r - 1) + 2 * b * R + b ^ (r - 1)
    Nat.ofDigits b
        ([0] ++
        (List.range (r - 2)).map (fun i => 2 + 4 * i) ++
        [4 * r - 5, 2] ++
        (List.range (r - 3)).map (fun i => 7 + 4 * i) ++
        [4 * r - 4, 4 * r - 2, 4 * r - 3] ++
        (List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i)) ++
        [3, 4 * r - 3] ++
        (List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i)) ++
        [1]) =
      m * (m + 1) := by
  intro b R m
  have hb1 : 1 < b := by dsimp [b]; omega
  have hR_int : (R : ℤ) * ((b : ℤ) - 1) = (b : ℤ) ^ (2 * r - 2) - 1 :=
    sub_one_mul_geom_div_int hb1
  have hof_nat :
      Nat.ofDigits b
          ([0] ++
          (List.range (r - 2)).map (fun i => 2 + 4 * i) ++
          [4 * r - 5, 2] ++
          (List.range (r - 3)).map (fun i => 7 + 4 * i) ++
          [4 * r - 4, 4 * r - 2, 4 * r - 3] ++
          (List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i)) ++
          [3, 4 * r - 3] ++
          (List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i)) ++
          [1]) =
        b * Nat.ofDigits b ((List.range (r - 2)).map (fun i => 2 + 4 * i)) +
        b ^ (r - 1) * ((4 * r - 5) + b * 2) +
        b ^ (r + 1) * Nat.ofDigits b ((List.range (r - 3)).map (fun i => 7 + 4 * i)) +
        b ^ (2 * r - 2) * ((4 * r - 4) + b * ((4 * r - 2) + b * (4 * r - 3))) +
        b ^ (2 * r + 1) * Nat.ofDigits b ((List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i))) +
        b ^ (3 * r - 2) * (3 + b * (4 * r - 3)) +
        b ^ (3 * r) * Nat.ofDigits b ((List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i))) +
        b ^ (4 * r - 2) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append,
      Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, zero_add,
      pow_one, mul_one]
    have e2 : 1 + (r - 2) = r - 1 := by omega
    have e3 : (r - 1) + (1 + 1) = r + 1 := by omega
    have e4 : (r + 1) + (r - 3) = 2 * r - 2 := by omega
    have e5 : (2 * r - 2) + (1 + 1 + 1) = 2 * r + 1 := by omega
    have e6 : (2 * r + 1) + (r - 3) = 3 * r - 2 := by omega
    have e7 : (3 * r - 2) + (1 + 1) = 3 * r := by omega
    have e8 : 3 * r + (r - 2) = 4 * r - 2 := by omega
    rw [e2, e3, e4, e5, e6, e7, e8]
  have hb_ne : ((b : ℤ) - 1) ^ 2 ≠ 0 := by
    have : (1 : ℤ) < (b : ℤ) := by exact_mod_cast hb1
    nlinarith
  suffices hz :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b
            ([0] ++
            (List.range (r - 2)).map (fun i => 2 + 4 * i) ++
            [4 * r - 5, 2] ++
            (List.range (r - 3)).map (fun i => 7 + 4 * i) ++
            [4 * r - 4, 4 * r - 2, 4 * r - 3] ++
            (List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i)) ++
            [3, 4 * r - 3] ++
            (List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i)) ++
            [1]) : ℕ) : ℤ) =
        ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) by
    exact Int.ofNat.inj (mul_left_cancel₀ hb_ne hz)
  set X : ℤ := (b : ℤ) ^ (r - 3)
  have hp_X : (b : ℤ) ^ (r - 3) = X := rfl
  have hp_rm2 : (b : ℤ) ^ (r - 2) = (b : ℤ) * X := by
    dsimp [X]; rw [← pow_succ']; congr 1; omega
  have hp_rm1 : (b : ℤ) ^ (r - 1) = (b : ℤ) ^ 2 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_r : (b : ℤ) ^ r = (b : ℤ) ^ 3 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_rp1 : (b : ℤ) ^ (r + 1) = (b : ℤ) ^ 4 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_2rm2 : (b : ℤ) ^ (2 * r - 2) = (b : ℤ) ^ 4 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_2rm1 : (b : ℤ) ^ (2 * r - 1) = (b : ℤ) ^ 5 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_2r : (b : ℤ) ^ (2 * r) = (b : ℤ) ^ 6 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_2rp1 : (b : ℤ) ^ (2 * r + 1) = (b : ℤ) ^ 7 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_3rm2 : (b : ℤ) ^ (3 * r - 2) = (b : ℤ) ^ 7 * X ^ 3 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_3r : (b : ℤ) ^ (3 * r) = (b : ℤ) ^ 9 * X ^ 3 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_4rm2 : (b : ℤ) ^ (4 * r - 2) = (b : ℤ) ^ 10 * X ^ 4 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hb_z : (b : ℤ) = 4 * (r : ℤ) := by dsimp [b]
  have h1 := ofDigits_ap_asc_int b 2 4 (r - 2)
  have h3 := ofDigits_ap_asc_int b 7 4 (r - 3)
  have h5 := ofDigits_ap_desc_int b 9 4 (r - 3)
  have h7 := ofDigits_ap_desc_int b 4 4 (r - 2)
  have hr2 : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hr3 : ((r - 3 : ℕ) : ℤ) = (r : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega)]; simp
  have he1 : (r - 2) + 1 = r - 1 := by omega
  have he3 : (r - 3) + 1 = r - 2 := by omega
  rw [he1, hr2, hp_rm1, hp_rm2] at h1
  rw [he3, hr3, hp_rm2, hp_X] at h3
  rw [hr3, hp_X] at h5
  rw [hr2, hp_rm2] at h7
  have h1' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ) =
        2 * ((b : ℤ) - 1) * ((b : ℤ) * X - 1) +
          ((b : ℤ) - 12) * ((b : ℤ) ^ 2 * X) - ((b : ℤ) - 8) * ((b : ℤ) * X) + 4 * (b : ℤ) := by
    rw [h1]; push_cast; rw [hb_z]; ring
  have h3' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 7 + 4 * i)) : ℕ) : ℤ) =
        7 * ((b : ℤ) - 1) * (X - 1) +
          ((b : ℤ) - 16) * ((b : ℤ) * X) - ((b : ℤ) - 12) * X + 4 * (b : ℤ) := by
    rw [h3]; push_cast; rw [hb_z]; ring
  have h5' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i))) : ℕ) : ℤ) =
        9 * ((b : ℤ) - 1) * (X - 1) + 4 * X - ((b : ℤ) - 12) * (b : ℤ) + ((b : ℤ) - 12) - 4 := by
    rw [h5]; push_cast; rw [hb_z]; ring
  have h7' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i))) : ℕ) : ℤ) =
        4 * ((b : ℤ) - 1) * ((b : ℤ) * X - 1) + 4 * ((b : ℤ) * X) -
          ((b : ℤ) - 8) * (b : ℤ) + ((b : ℤ) - 8) - 4 := by
    rw [h7]; push_cast; rw [hb_z]; ring
  have hc5 : ((4 * r - 5 : ℕ) : ℤ) = (b : ℤ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]
  have hc4 : ((4 * r - 4 : ℕ) : ℤ) = (b : ℤ) - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]
  have hc3 : ((4 * r - 3 : ℕ) : ℤ) = (b : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]
  have hc2 : ((4 * r - 2 : ℕ) : ℤ) = (b : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]
  have hm_int :
      ((b : ℤ) - 1) * (m : ℤ) =
        (b : ℤ) ^ 6 * X ^ 2 + (b : ℤ) ^ 5 * X ^ 2 +
          (b : ℤ) ^ 3 * X - (b : ℤ) ^ 2 * X - 2 * (b : ℤ) := by
    dsimp [m]
    calc
      ((b : ℤ) - 1) * ((b : ℤ) ^ (2 * r - 1) + 2 * (b : ℤ) * (R : ℤ) + (b : ℤ) ^ (r - 1))
          = ((b : ℤ) - 1) * (b : ℤ) ^ (2 * r - 1) +
              2 * (b : ℤ) * ((R : ℤ) * ((b : ℤ) - 1)) +
              ((b : ℤ) - 1) * (b : ℤ) ^ (r - 1) := by
            ring
      _ = ((b : ℤ) - 1) * (b : ℤ) ^ (2 * r - 1) +
            2 * (b : ℤ) * ((b : ℤ) ^ (2 * r - 2) - 1) +
            ((b : ℤ) - 1) * (b : ℤ) ^ (r - 1) := by
            rw [hR_int]
      _ = (b : ℤ) ^ 6 * X ^ 2 + (b : ℤ) ^ 5 * X ^ 2 +
            (b : ℤ) ^ 3 * X - (b : ℤ) ^ 2 * X - 2 * (b : ℤ) := by
            rw [hp_2rm1, hp_2rm2, hp_rm1]
            ring
  have h_rhs :
      ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
        ((b : ℤ) ^ 6 * X ^ 2 + (b : ℤ) ^ 5 * X ^ 2 +
            (b : ℤ) ^ 3 * X - (b : ℤ) ^ 2 * X - 2 * (b : ℤ)) *
          ((b : ℤ) ^ 6 * X ^ 2 + (b : ℤ) ^ 5 * X ^ 2 +
            (b : ℤ) ^ 3 * X - (b : ℤ) ^ 2 * X - 2 * (b : ℤ) + ((b : ℤ) - 1)) := by
    have hfac :
        ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
          (((b : ℤ) - 1) * (m : ℤ)) * ((((b : ℤ) - 1) * (m : ℤ)) + ((b : ℤ) - 1)) := by
      push_cast; ring
    rw [hfac, hm_int]
  rw [hof_nat, h_rhs]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc5, hc4, hc3, hc2, hp_rm1, hp_rp1, hp_2rm2, hp_2rp1, hp_3rm2, hp_3r, hp_4rm2]
  calc
    ((b : ℤ) - 1) ^ 2 *
        ((b : ℤ) * ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ) +
          (b : ℤ) ^ 2 * X * ((b : ℤ) - 5 + (b : ℤ) * 2) +
          (b : ℤ) ^ 4 * X *
            ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 7 + 4 * i)) : ℕ) : ℤ) +
          (b : ℤ) ^ 4 * X ^ 2 * ((b : ℤ) - 4 + (b : ℤ) * ((b : ℤ) - 2 + (b : ℤ) * ((b : ℤ) - 3))) +
          (b : ℤ) ^ 7 * X ^ 2 *
            ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i))) : ℕ) : ℤ) +
          (b : ℤ) ^ 7 * X ^ 3 * (3 + (b : ℤ) * ((b : ℤ) - 3)) +
          (b : ℤ) ^ 9 * X ^ 3 *
            ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i))) : ℕ) : ℤ) +
          (b : ℤ) ^ 10 * X ^ 4)
        = (b : ℤ) * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 2 * X) * (((b : ℤ) - 5) + 2 * (b : ℤ)) +
          (b : ℤ) ^ 4 * X * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 7 + 4 * i)) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 4 * X ^ 2) *
            (((b : ℤ) - 4) + (b : ℤ) * (((b : ℤ) - 2) + (b : ℤ) * ((b : ℤ) - 3))) +
          (b : ℤ) ^ 7 * X ^ 2 * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i))) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 7 * X ^ 3) * (3 + (b : ℤ) * ((b : ℤ) - 3)) +
          (b : ℤ) ^ 9 * X ^ 3 * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i))) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 10 * X ^ 4) := by
        ring
    _ = _ := by
        rw [h1', h3', h5', h7']
        exact family1_poly (b : ℤ) X

theorem sharp_ceiling_h1_4r_exact_digits {r : ℕ} (hr : 3 ≤ r) :
    let b := 4 * r
    let R := (b ^ (2 * r - 2) - 1) / (b - 1)
    let m := b ^ (2 * r - 1) + 2 * b * R + b ^ (r - 1)
    Nat.digits b (m * (m + 1)) =
      [0] ++
      (List.range (r - 2)).map (fun i => 2 + 4 * i) ++
      [4 * r - 5, 2] ++
      (List.range (r - 3)).map (fun i => 7 + 4 * i) ++
      [4 * r - 4, 4 * r - 2, 4 * r - 3] ++
      (List.range (r - 3)).map (fun i => 9 + 4 * ((r - 3) - 1 - i)) ++
      [3, 4 * r - 3] ++
      (List.range (r - 2)).map (fun i => 4 + 4 * ((r - 2) - 1 - i)) ++
      [1] := by
  intro b R m
  have hof := family1_ofDigits_eq hr
  dsimp only at hof
  rw [← hof]
  have hb1 : 1 < b := by dsimp [b]; omega
  apply Nat.digits_ofDigits b hb1
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (((((((rfl | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) |
      (rfl | rfl | rfl)) | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl <;>
      · dsimp [b]; omega
  · intro hne
    simp

theorem sharp_ceiling_h1_4r_forb0_miss2 {r : ℕ} (hr : 3 ≤ r) :
    let b := 4 * r
    let R := (b ^ (2 * r - 2) - 1) / (b - 1)
    let m := b ^ (2 * r - 1) + 2 * b * R + b ^ (r - 1)
    0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      (∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 5 ∧ d ≠ b - 6) ∧
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {5, b - 6} ∧
      (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
  intro b R m
  have hdig := sharp_ceiling_h1_4r_exact_digits hr
  dsimp only at hdig
  have hm_pos : 0 < m := by
    have hpow : 0 < b ^ (2 * r - 1) := Nat.pow_pos (by dsimp [b]; omega)
    dsimp [m]; omega
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hdig]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    dsimp [b]; omega
  have hmem : ∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 5 ∧ d ≠ b - 6 := by
    intro d
    rw [hdig]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range]
    constructor
    · intro hd
      rcases hd with (((((((rfl | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) |
        (rfl | rfl | rfl)) | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl <;>
        · dsimp [b]; omega
    · rintro ⟨hlt, h5, hbm6⟩
      dsimp [b] at hlt hbm6
      have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · by_cases hd0 : d = 0
        · left; left; left; left; left; left; left; left; exact hd0
        · by_cases hdtop : d = 4 * r - 4
          · left; left; left; left; right; left; exact hdtop
          · left; right
            refine ⟨(r - 2) - 1 - (d / 4 - 1), by omega, by omega⟩
      · by_cases hd1 : d = 1
        · right; exact hd1
        · by_cases hdtop : d = 4 * r - 3
          · left; left; right; right; exact hdtop
          · left; left; left; right
            refine ⟨(r - 3) - 1 - ((d - 9) / 4), by omega, by omega⟩
      · by_cases hdtop : d = 4 * r - 2
        · left; left; left; left; right; right; left; exact hdtop
        · left; left; left; left; left; left; left; right
          refine ⟨(d - 2) / 4, by omega, by omega⟩
      · by_cases hd3 : d = 3
        · left; left; right; left; exact hd3
        · by_cases hdtop : d = 4 * r - 5
          · left; left; left; left; left; left; right; left; exact hdtop
          · left; left; left; left; left; right
            refine ⟨(d - 7) / 4, by omega, by omega⟩
  have hforb : b - 1 ∉ Nat.digits b (m * (m + 1)) := by
    intro h
    have ⟨hlt, _, _⟩ := (hmem (b - 1)).mp h
    omega
  have hfinset :
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {5, b - 6} := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hmem, not_or]
  have hcard : (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
    rw [hfinset]
    have h := card_range_sdiff_pair (N := b - 1) (a := 5) (c := b - 6)
      (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    dsimp [b] at h ⊢
    omega
  exact ⟨hm_pos, hlen, hforb, hmem, hfinset, hcard⟩

-- ============================================================================
-- Family 2: b = 8 * r + 2 (r >= 2)
-- ============================================================================

private lemma family2_poly (b X : ℤ) :
    b * (2 * (b - 1) * (b ^ 3 * X - 1) + (b - 6) * (b ^ 4 * X) - (b - 2) * (b ^ 3 * X) + 4 * b) +
      (b - 1) ^ 2 * (b ^ 4 * X) +
      b ^ 5 * X * (9 * (b - 1) * (X - 1) + (b - 18) * (b * X) - (b - 14) * X + 4 * b) +
      (b - 1) ^ 2 * (b ^ 5 * X ^ 2) *
        ((b - 5) + b * ((b - 2) + b * ((b - 3) + b * (b - 6)))) +
      b ^ 9 * X ^ 2 * (7 * (b - 1) * (X - 1) + 4 * X - (b - 14) * b + (b - 14) - 4) +
      (b - 1) ^ 2 * (b ^ 9 * X ^ 3) * (3 + b * (b - 3)) +
      b ^ 11 * X ^ 3 * (4 * (b - 1) * (b * X - 1) + 4 * (b * X) - (b - 10) * b + (b - 10) - 4) +
      (b - 1) ^ 2 * (b ^ 12 * X ^ 4) =
    (b ^ 7 * X ^ 2 + b ^ 6 * X ^ 2 + b ^ 5 * X - b ^ 4 * X - 2 * b) *
      (b ^ 7 * X ^ 2 + b ^ 6 * X ^ 2 + b ^ 5 * X - b ^ 4 * X - 2 * b + (b - 1)) := by
  ring

private lemma family2_ofDigits_eq {r : ℕ} (hr : 2 ≤ r) :
    let b := 8 * r + 2
    let R := (b ^ (4 * r - 1) - 1) / (b - 1)
    let m := b ^ (4 * r) + 2 * b * R + b ^ (2 * r + 1)
    Nat.ofDigits b
        ([0] ++
        (List.range (2 * r)).map (fun i => 2 + 4 * i) ++
        [1] ++
        (List.range (2 * r - 3)).map (fun i => 9 + 4 * i) ++
        [8 * r - 3, 8 * r, 8 * r - 1, 8 * r - 4] ++
        (List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i)) ++
        [3, 8 * r - 1] ++
        (List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i)) ++
        [1]) =
      m * (m + 1) := by
  intro b R m
  have hb1 : 1 < b := by dsimp [b]; omega
  have hR_int : (R : ℤ) * ((b : ℤ) - 1) = (b : ℤ) ^ (4 * r - 1) - 1 :=
    sub_one_mul_geom_div_int hb1
  have hof_nat :
      Nat.ofDigits b
          ([0] ++
          (List.range (2 * r)).map (fun i => 2 + 4 * i) ++
          [1] ++
          (List.range (2 * r - 3)).map (fun i => 9 + 4 * i) ++
          [8 * r - 3, 8 * r, 8 * r - 1, 8 * r - 4] ++
          (List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i)) ++
          [3, 8 * r - 1] ++
          (List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i)) ++
          [1]) =
        b * Nat.ofDigits b ((List.range (2 * r)).map (fun i => 2 + 4 * i)) +
        b ^ (2 * r + 1) +
        b ^ (2 * r + 2) * Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 9 + 4 * i)) +
        b ^ (4 * r - 1) * ((8 * r - 3) + b * (8 * r + b * ((8 * r - 1) + b * (8 * r - 4)))) +
        b ^ (4 * r + 3) *
          Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i))) +
        b ^ (6 * r) * (3 + b * (8 * r - 1)) +
        b ^ (6 * r + 2) *
          Nat.ofDigits b ((List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i))) +
        b ^ (8 * r) := by
    rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append,
      Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range, Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, zero_add,
      pow_one, mul_one]
    have e2 : 1 + 2 * r = 2 * r + 1 := by omega
    have e3 : (2 * r + 1) + 1 = 2 * r + 2 := by omega
    have e4 : (2 * r + 2) + (2 * r - 3) = 4 * r - 1 := by omega
    have e5 : (4 * r - 1) + (1 + 1 + 1 + 1) = 4 * r + 3 := by omega
    have e6 : (4 * r + 3) + (2 * r - 3) = 6 * r := by omega
    have e7 : 6 * r + (1 + 1) = 6 * r + 2 := by omega
    have e8 : (6 * r + 2) + (2 * r - 2) = 8 * r := by omega
    rw [e2, e3, e4, e5, e6, e7, e8]
  have hb_ne : ((b : ℤ) - 1) ^ 2 ≠ 0 := by
    have : (1 : ℤ) < (b : ℤ) := by exact_mod_cast hb1
    nlinarith
  suffices hz :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b
            ([0] ++
            (List.range (2 * r)).map (fun i => 2 + 4 * i) ++
            [1] ++
            (List.range (2 * r - 3)).map (fun i => 9 + 4 * i) ++
            [8 * r - 3, 8 * r, 8 * r - 1, 8 * r - 4] ++
            (List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i)) ++
            [3, 8 * r - 1] ++
            (List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i)) ++
            [1]) : ℕ) : ℤ) =
        ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) by
    exact Int.ofNat.inj (mul_left_cancel₀ hb_ne hz)
  set X : ℤ := (b : ℤ) ^ (2 * r - 3)
  have hp_X : (b : ℤ) ^ (2 * r - 3) = X := rfl
  have hp_2rm2 : (b : ℤ) ^ (2 * r - 2) = (b : ℤ) * X := by
    dsimp [X]; rw [← pow_succ']; congr 1; omega
  have hp_2r : (b : ℤ) ^ (2 * r) = (b : ℤ) ^ 3 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_2rp1 : (b : ℤ) ^ (2 * r + 1) = (b : ℤ) ^ 4 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_2rp2 : (b : ℤ) ^ (2 * r + 2) = (b : ℤ) ^ 5 * X := by
    dsimp [X]; rw [← pow_add]; congr 1; omega
  have hp_4rm1 : (b : ℤ) ^ (4 * r - 1) = (b : ℤ) ^ 5 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_4r : (b : ℤ) ^ (4 * r) = (b : ℤ) ^ 6 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_4rp3 : (b : ℤ) ^ (4 * r + 3) = (b : ℤ) ^ 9 * X ^ 2 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_6r : (b : ℤ) ^ (6 * r) = (b : ℤ) ^ 9 * X ^ 3 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_6rp2 : (b : ℤ) ^ (6 * r + 2) = (b : ℤ) ^ 11 * X ^ 3 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_8r : (b : ℤ) ^ (8 * r) = (b : ℤ) ^ 12 * X ^ 4 := by
    dsimp [X]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hb_z : (b : ℤ) = 8 * (r : ℤ) + 2 := by dsimp [b]
  have h1 := ofDigits_ap_asc_int b 2 4 (2 * r)
  have h3 := ofDigits_ap_asc_int b 9 4 (2 * r - 3)
  have h5 := ofDigits_ap_desc_int b 7 4 (2 * r - 3)
  have h7 := ofDigits_ap_desc_int b 4 4 (2 * r - 2)
  have hr3 : ((2 * r - 3 : ℕ) : ℤ) = 2 * (r : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hr2 : ((2 * r - 2 : ℕ) : ℤ) = 2 * (r : ℤ) - 2 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have he3 : (2 * r - 3) + 1 = 2 * r - 2 := by omega
  rw [hp_2rp1, hp_2r] at h1
  rw [he3, hr3, hp_2rm2, hp_X] at h3
  rw [hr3, hp_X] at h5
  rw [hr2, hp_2rm2] at h7
  have h1' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (2 * r)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ) =
        2 * ((b : ℤ) - 1) * ((b : ℤ) ^ 3 * X - 1) +
          ((b : ℤ) - 6) * ((b : ℤ) ^ 4 * X) - ((b : ℤ) - 2) * ((b : ℤ) ^ 3 * X) + 4 * (b : ℤ) := by
    rw [h1]; push_cast; rw [hb_z]; ring
  have h3' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 9 + 4 * i)) : ℕ) : ℤ) =
        9 * ((b : ℤ) - 1) * (X - 1) +
          ((b : ℤ) - 18) * ((b : ℤ) * X) - ((b : ℤ) - 14) * X + 4 * (b : ℤ) := by
    rw [h3]; push_cast; rw [hb_z]; ring
  have h5' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i))) : ℕ) : ℤ) =
        7 * ((b : ℤ) - 1) * (X - 1) + 4 * X - ((b : ℤ) - 14) * (b : ℤ) + ((b : ℤ) - 14) - 4 := by
    rw [h5]; push_cast; rw [hb_z]; ring
  have h7' :
      ((b : ℤ) - 1) ^ 2 *
          ((Nat.ofDigits b ((List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i))) : ℕ) : ℤ) =
        4 * ((b : ℤ) - 1) * ((b : ℤ) * X - 1) + 4 * ((b : ℤ) * X) -
          ((b : ℤ) - 10) * (b : ℤ) + ((b : ℤ) - 10) - 4 := by
    rw [h7]; push_cast; rw [hb_z]; ring
  have hc0 : 8 * (r : ℤ) = (b : ℤ) - 2 := by rw [hb_z]; ring
  have hc1 : ((8 * r - 1 : ℕ) : ℤ) = (b : ℤ) - 3 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]; ring
  have hc3 : ((8 * r - 3 : ℕ) : ℤ) = (b : ℤ) - 5 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]; ring
  have hc4 : ((8 * r - 4 : ℕ) : ℤ) = (b : ℤ) - 6 := by
    rw [Nat.cast_sub (by omega)]; push_cast; rw [hb_z]; ring
  have hm_int :
      ((b : ℤ) - 1) * (m : ℤ) =
        (b : ℤ) ^ 7 * X ^ 2 + (b : ℤ) ^ 6 * X ^ 2 +
          (b : ℤ) ^ 5 * X - (b : ℤ) ^ 4 * X - 2 * (b : ℤ) := by
    dsimp [m]
    calc
      ((b : ℤ) - 1) * ((b : ℤ) ^ (4 * r) + 2 * (b : ℤ) * (R : ℤ) + (b : ℤ) ^ (2 * r + 1))
          = ((b : ℤ) - 1) * (b : ℤ) ^ (4 * r) +
              2 * (b : ℤ) * ((R : ℤ) * ((b : ℤ) - 1)) +
              ((b : ℤ) - 1) * (b : ℤ) ^ (2 * r + 1) := by
            ring
      _ = ((b : ℤ) - 1) * (b : ℤ) ^ (4 * r) +
            2 * (b : ℤ) * ((b : ℤ) ^ (4 * r - 1) - 1) +
            ((b : ℤ) - 1) * (b : ℤ) ^ (2 * r + 1) := by
            rw [hR_int]
      _ = (b : ℤ) ^ 7 * X ^ 2 + (b : ℤ) ^ 6 * X ^ 2 +
            (b : ℤ) ^ 5 * X - (b : ℤ) ^ 4 * X - 2 * (b : ℤ) := by
            rw [hp_4r, hp_4rm1, hp_2rp1]
            ring
  have h_rhs :
      ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
        ((b : ℤ) ^ 7 * X ^ 2 + (b : ℤ) ^ 6 * X ^ 2 +
            (b : ℤ) ^ 5 * X - (b : ℤ) ^ 4 * X - 2 * (b : ℤ)) *
          ((b : ℤ) ^ 7 * X ^ 2 + (b : ℤ) ^ 6 * X ^ 2 +
            (b : ℤ) ^ 5 * X - (b : ℤ) ^ 4 * X - 2 * (b : ℤ) + ((b : ℤ) - 1)) := by
    have hfac :
        ((b : ℤ) - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
          (((b : ℤ) - 1) * (m : ℤ)) * ((((b : ℤ) - 1) * (m : ℤ)) + ((b : ℤ) - 1)) := by
      push_cast; ring
    rw [hfac, hm_int]
  rw [hof_nat, h_rhs]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc4, hc3, hc1, hc0, hp_2rp1, hp_2rp2, hp_4rm1, hp_4rp3, hp_6r, hp_6rp2, hp_8r]
  calc
    ((b : ℤ) - 1) ^ 2 *
        ((b : ℤ) * ((Nat.ofDigits b ((List.range (2 * r)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ) +
          (b : ℤ) ^ 4 * X +
          (b : ℤ) ^ 5 * X *
            ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 9 + 4 * i)) : ℕ) : ℤ) +
          (b : ℤ) ^ 5 * X ^ 2 *
            ((b : ℤ) - 5 + (b : ℤ) * ((b : ℤ) - 2 + (b : ℤ) * ((b : ℤ) - 3 + (b : ℤ) * ((b : ℤ) - 6)))) +
          (b : ℤ) ^ 9 * X ^ 2 *
            ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i))) : ℕ) : ℤ) +
          (b : ℤ) ^ 9 * X ^ 3 * (3 + (b : ℤ) * ((b : ℤ) - 3)) +
          (b : ℤ) ^ 11 * X ^ 3 *
            ((Nat.ofDigits b ((List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i))) : ℕ) : ℤ) +
          (b : ℤ) ^ 12 * X ^ 4)
        = (b : ℤ) * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (2 * r)).map (fun i => 2 + 4 * i)) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 4 * X) +
          (b : ℤ) ^ 5 * X * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 9 + 4 * i)) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 5 * X ^ 2) *
            (((b : ℤ) - 5) + (b : ℤ) * (((b : ℤ) - 2) + (b : ℤ) * (((b : ℤ) - 3) + (b : ℤ) * ((b : ℤ) - 6)))) +
          (b : ℤ) ^ 9 * X ^ 2 * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i))) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 9 * X ^ 3) * (3 + (b : ℤ) * ((b : ℤ) - 3)) +
          (b : ℤ) ^ 11 * X ^ 3 * (((b : ℤ) - 1) ^ 2 *
            ((Nat.ofDigits b ((List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i))) : ℕ) : ℤ)) +
          ((b : ℤ) - 1) ^ 2 * ((b : ℤ) ^ 12 * X ^ 4) := by
        ring
    _ = _ := by
        rw [h1', h3', h5', h7']
        exact family2_poly (b : ℤ) X

theorem sharp_ceiling_h3_8r2_exact_digits {r : ℕ} (hr : 2 ≤ r) :
    let b := 8 * r + 2
    let R := (b ^ (4 * r - 1) - 1) / (b - 1)
    let m := b ^ (4 * r) + 2 * b * R + b ^ (2 * r + 1)
    Nat.digits b (m * (m + 1)) =
      [0] ++
      (List.range (2 * r)).map (fun i => 2 + 4 * i) ++
      [1] ++
      (List.range (2 * r - 3)).map (fun i => 9 + 4 * i) ++
      [8 * r - 3, 8 * r, 8 * r - 1, 8 * r - 4] ++
      (List.range (2 * r - 3)).map (fun i => 7 + 4 * ((2 * r - 3) - 1 - i)) ++
      [3, 8 * r - 1] ++
      (List.range (2 * r - 2)).map (fun i => 4 + 4 * ((2 * r - 2) - 1 - i)) ++
      [1] := by
  intro b R m
  have hof := family2_ofDigits_eq hr
  dsimp only at hof
  rw [← hof]
  have hb1 : 1 < b := by dsimp [b]; omega
  apply Nat.digits_ofDigits b hb1
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range] at hx
    rcases hx with (((((((rfl | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) |
      (rfl | rfl | rfl | rfl)) | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl <;>
      · dsimp [b]; omega
  · intro hne
    simp

theorem sharp_ceiling_h3_8r2_forb0_miss2 {r : ℕ} (hr : 2 ≤ r) :
    let b := 8 * r + 2
    let R := (b ^ (4 * r - 1) - 1) / (b - 1)
    let m := b ^ (4 * r) + 2 * b * R + b ^ (2 * r + 1)
    0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      (∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 5 ∧ d ≠ b - 7) ∧
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {5, b - 7} ∧
      (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
  intro b R m
  have hdig := sharp_ceiling_h3_8r2_exact_digits hr
  dsimp only at hdig
  have hm_pos : 0 < m := by
    have hpow : 0 < b ^ (4 * r) := Nat.pow_pos (by dsimp [b]; omega)
    dsimp [m]; omega
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hdig]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    dsimp [b]; omega
  have hmem : ∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 5 ∧ d ≠ b - 7 := by
    intro d
    rw [hdig]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_range]
    constructor
    · intro hd
      rcases hd with (((((((rfl | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl⟩) |
        (rfl | rfl | rfl | rfl)) | ⟨i, hi, rfl⟩) | (rfl | rfl)) | ⟨i, hi, rfl⟩) | rfl <;>
        · dsimp [b]; omega
    · rintro ⟨hlt, h5, hbm7⟩
      dsimp [b] at hlt hbm7
      have hmod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
      rcases hmod with h0 | h1 | h2 | h3
      · by_cases hd0 : d = 0
        · left; left; left; left; left; left; left; left; exact hd0
        · by_cases hdt1 : d = 8 * r - 4
          · left; left; left; left; right; right; right; right; exact hdt1
          · by_cases hdt2 : d = 8 * r
            · left; left; left; left; right; right; left; exact hdt2
            · left; right
              refine ⟨(2 * r - 2) - 1 - (d / 4 - 1), by omega, by omega⟩
      · by_cases hd1 : d = 1
        · right; exact hd1
        · by_cases hdt : d = 8 * r - 3
          · left; left; left; left; right; left; exact hdt
          · left; left; left; left; left; right
            refine ⟨(d - 9) / 4, by omega, by omega⟩
      · left; left; left; left; left; left; left; right
        refine ⟨(d - 2) / 4, by omega, by omega⟩
      · by_cases hd3 : d = 3
        · left; left; right; left; exact hd3
        · by_cases hdt : d = 8 * r - 1
          · left; left; right; right; exact hdt
          · left; left; left; right
            refine ⟨(2 * r - 3) - 1 - ((d - 7) / 4), by omega, by omega⟩
  have hforb : b - 1 ∉ Nat.digits b (m * (m + 1)) := by
    intro h
    have ⟨hlt, _, _⟩ := (hmem (b - 1)).mp h
    omega
  have hfinset :
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {5, b - 7} := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hmem, not_or]
  have hcard : (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
    rw [hfinset]
    have h := card_range_sdiff_pair (N := b - 1) (a := 5) (c := b - 7)
      (by dsimp [b]; omega) (by dsimp [b]; omega) (by dsimp [b]; omega)
    dsimp [b] at h ⊢
    omega
  exact ⟨hm_pos, hlen, hforb, hmem, hfinset, hcard⟩

-- ============================================================================
-- Family 3: b = 8 * r + 6 (r >= 1)
-- ============================================================================

private lemma family3_root_bound {r : ℕ} (hr : 1 ≤ r) :
    let b := 8 * r + 6
    let Q := (b ^ (4 * r + 2) - 1) / (b + 1)
    b ^ (2 * r + 1) < 2 * b * Q := by
  intro b Q
  have hb : 2 ≤ b := by dsimp [b]; omega
  have hdvd : b + 1 ∣ b ^ (4 * r + 2) - 1 := by
    have he : 4 * r + 2 = 2 * (2 * r + 1) := by omega
    rw [he]
    exact add_one_dvd_even_pow_sub_one b (2 * r + 1)
  have hQ_mul : Q * (b + 1) = b ^ (4 * r + 2) - 1 := Nat.div_mul_cancel hdvd
  have hpow_gt : 1 < b ^ (2 * r + 1) := by
    calc
      1 < 2 := by norm_num
      _ ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (2 * r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_le : b ^ (2 * r + 1) * b ≤ b ^ (4 * r + 2) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_lt : b ^ (2 * r + 1) + 1 < b ^ (4 * r + 2) := by
    have hmul2 : b ^ (2 * r + 1) * 2 ≤ b ^ (2 * r + 1) * b :=
      Nat.mul_le_mul_left _ hb
    omega
  have hsub_lt : b ^ (2 * r + 1) < b ^ (4 * r + 2) - 1 := by omega
  have hstrict : b ^ (2 * r + 1) * (b + 1) < 2 * b * Q * (b + 1) := by
    calc
      b ^ (2 * r + 1) * (b + 1)
          ≤ b ^ (2 * r + 1) * (2 * b) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * b * b ^ (2 * r + 1) := by ring
      _ < 2 * b * (b ^ (4 * r + 2) - 1) := Nat.mul_lt_mul_of_pos_left hsub_lt (by omega)
      _ = 2 * b * (Q * (b + 1)) := by rw [hQ_mul]
      _ = 2 * b * Q * (b + 1) := by ring
  exact Nat.lt_of_mul_lt_mul_right hstrict

private lemma family3_poly (b Y : ℤ) :
    b * ((12 * (b ^ 2 - 1) * (b ^ 2 * Y - 1) + 8 * (b ^ 2 * Y) - (b - 6) * b ^ 2 + (b - 6) - 8) +
        b * (5 * (b ^ 2 - 1) * (b ^ 2 * Y - 1) + (b - 14) * (b ^ 4 * Y) - (b - 6) * (b ^ 2 * Y) + 8 * b ^ 2)) +
      (b ^ 2 - 1) ^ 2 * (b ^ 3 * Y) * (3 + 3 * b) +
      b ^ 5 * Y * ((15 * (b ^ 2 - 1) * (Y - 1) + 8 * Y - (b - 14) * b ^ 2 + (b - 14) - 8) +
        b * (10 * (b ^ 2 - 1) * (Y - 1) + (b - 22) * (b ^ 2 * Y) - (b - 14) * Y + 8 * b ^ 2)) +
      (b ^ 2 - 1) ^ 2 * (b ^ 5 * Y ^ 2) * (7 + b * ((b - 3) + b)) +
      b ^ 8 * Y ^ 2 * ((8 * (b ^ 2 - 1) * (b ^ 2 * Y - 1) + 8 * (b ^ 2 * Y) - (b - 6) * b ^ 2 + (b - 6) - 8) +
        b * (9 * (b ^ 2 - 1) * (b ^ 2 * Y - 1) + (b - 14) * (b ^ 4 * Y) - (b - 6) * (b ^ 2 * Y) + 8 * b ^ 2)) +
      (b ^ 2 - 1) ^ 2 * (b ^ 10 * Y ^ 3) * ((b - 4) + 6 * b) +
      b ^ 12 * Y ^ 3 * ((11 * (b ^ 2 - 1) * (Y - 1) + 8 * Y - (b - 14) * b ^ 2 + (b - 14) - 8) +
        b * (14 * (b ^ 2 - 1) * (Y - 1) + (b - 22) * (b ^ 2 * Y) - (b - 14) * Y + 8 * b ^ 2)) +
      (b ^ 2 - 1) ^ 2 * (b ^ 12 * Y ^ 4) * 3 =
    ((b - 1) * (2 * b ^ 7 * Y ^ 2 - b ^ 4 * Y - b ^ 3 * Y - 2 * b)) *
      ((b - 1) * (2 * b ^ 7 * Y ^ 2 - b ^ 4 * Y - b ^ 3 * Y - 2 * b) + (b ^ 2 - 1)) := by
  ring

private lemma family3_ofDigits_eq {r : ℕ} (hr : 1 ≤ r) :
    let b := 8 * r + 6
    let Q := (b ^ (4 * r + 2) - 1) / (b + 1)
    let m := 2 * b * Q - b ^ (2 * r + 1)
    Nat.ofDigits b
        ([0] ++
        (List.range r).flatMap (fun i => [12 + 8 * (r - 1 - i), 5 + 8 * i]) ++
        [3, 3] ++
        (List.range (r - 1)).flatMap (fun i => [15 + 8 * ((r - 1) - 1 - i), 10 + 8 * i]) ++
        [7, 8 * r + 3, 1] ++
        (List.range r).flatMap (fun i => [8 + 8 * (r - 1 - i), 9 + 8 * i]) ++
        [8 * r + 2, 6] ++
        (List.range (r - 1)).flatMap (fun i => [11 + 8 * ((r - 1) - 1 - i), 14 + 8 * i]) ++
        [3]) =
      m * (m + 1) := by
  intro b Q m
  have hb1 : 1 < b := by dsimp [b]; omega
  have hlt : b ^ (2 * r + 1) < 2 * b * Q := family3_root_bound hr
  have hQ_int : (Q : ℤ) * ((b : ℤ) + 1) = (b : ℤ) ^ (4 * r + 2) - 1 := by
    have h := add_one_mul_alt_geom_div_int (b := b) (k := 2 * r + 1) (by omega)
    have he : 2 * (2 * r + 1) = 4 * r + 2 := by omega
    rw [he] at h
    exact h
  have hof_nat :
      Nat.ofDigits b
          ([0] ++
          (List.range r).flatMap (fun i => [12 + 8 * (r - 1 - i), 5 + 8 * i]) ++
          [3, 3] ++
          (List.range (r - 1)).flatMap (fun i => [15 + 8 * ((r - 1) - 1 - i), 10 + 8 * i]) ++
          [7, 8 * r + 3, 1] ++
          (List.range r).flatMap (fun i => [8 + 8 * (r - 1 - i), 9 + 8 * i]) ++
          [8 * r + 2, 6] ++
          (List.range (r - 1)).flatMap (fun i => [11 + 8 * ((r - 1) - 1 - i), 14 + 8 * i]) ++
          [3]) =
        b * (Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 12 + 8 * (r - 1 - i))) +
            b * Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 5 + 8 * i))) +
        b ^ (2 * r + 1) * (3 + 3 * b) +
        b ^ (2 * r + 3) *
          (Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 15 + 8 * ((r - 1) - 1 - i))) +
            b * Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 10 + 8 * i))) +
        b ^ (4 * r + 1) * (7 + b * ((8 * r + 3) + b)) +
        b ^ (4 * r + 4) *
          (Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 8 + 8 * (r - 1 - i))) +
            b * Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 9 + 8 * i))) +
        b ^ (6 * r + 4) * ((8 * r + 2) + 6 * b) +
        b ^ (6 * r + 6) *
          (Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 11 + 8 * ((r - 1) - 1 - i))) +
            b * Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 14 + 8 * i))) +
        b ^ (8 * r + 4) * 3 := by
    rw [Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append,
      Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append]
    rw [ofDigits_flatMap_pair, ofDigits_flatMap_pair, ofDigits_flatMap_pair, ofDigits_flatMap_pair]
    simp only [List.length_append, List.length_cons, List.length_nil, length_flatMap_pair,
      Nat.ofDigits_cons, Nat.ofDigits_nil, mul_zero, add_zero, zero_add, pow_one, mul_one]
    have e2 : 1 + 2 * r = 2 * r + 1 := by omega
    have e3 : (2 * r + 1) + (1 + 1) = 2 * r + 3 := by omega
    have e4 : (2 * r + 3) + 2 * (r - 1) = 4 * r + 1 := by omega
    have e5 : (4 * r + 1) + (1 + 1 + 1) = 4 * r + 4 := by omega
    have e6 : (4 * r + 4) + 2 * r = 6 * r + 4 := by omega
    have e7 : (6 * r + 4) + (1 + 1) = 6 * r + 6 := by omega
    have e8 : (6 * r + 6) + 2 * (r - 1) = 8 * r + 4 := by omega
    rw [e2, e3, e4, e5, e6, e7, e8]
    ring
  have hb2_ne : ((b : ℤ) ^ 2 - 1) ^ 2 ≠ 0 := by
    have h1 : (1 : ℤ) < (b : ℤ) := by exact_mod_cast hb1
    have h2 : (0 : ℤ) < (b : ℤ) ^ 2 - 1 := by nlinarith
    exact pow_ne_zero 2 (ne_of_gt h2)
  suffices hz :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits b
            ([0] ++
            (List.range r).flatMap (fun i => [12 + 8 * (r - 1 - i), 5 + 8 * i]) ++
            [3, 3] ++
            (List.range (r - 1)).flatMap (fun i => [15 + 8 * ((r - 1) - 1 - i), 10 + 8 * i]) ++
            [7, 8 * r + 3, 1] ++
            (List.range r).flatMap (fun i => [8 + 8 * (r - 1 - i), 9 + 8 * i]) ++
            [8 * r + 2, 6] ++
            (List.range (r - 1)).flatMap (fun i => [11 + 8 * ((r - 1) - 1 - i), 14 + 8 * i]) ++
            [3]) : ℕ) : ℤ) =
        ((b : ℤ) ^ 2 - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) by
    exact Int.ofNat.inj (mul_left_cancel₀ hb2_ne hz)
  set Y : ℤ := (b : ℤ) ^ (2 * (r - 1))
  have hp_sq_rm1 : ((b ^ 2 : ℕ) : ℤ) ^ (r - 1) = Y := by
    dsimp [Y]; rw [← pow_mul]
  have hp_sq_r : ((b ^ 2 : ℕ) : ℤ) ^ r = (b : ℤ) ^ 2 * Y := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_sq_rp1 : ((b ^ 2 : ℕ) : ℤ) ^ (r + 1) = (b : ℤ) ^ 4 * Y := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_2rp1 : (b : ℤ) ^ (2 * r + 1) = (b : ℤ) ^ 3 * Y := by
    dsimp [Y]; rw [← pow_add]; congr 1; omega
  have hp_2rp3 : (b : ℤ) ^ (2 * r + 3) = (b : ℤ) ^ 5 * Y := by
    dsimp [Y]; rw [← pow_add]; congr 1; omega
  have hp_4rp1 : (b : ℤ) ^ (4 * r + 1) = (b : ℤ) ^ 5 * Y ^ 2 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_4rp2 : (b : ℤ) ^ (4 * r + 2) = (b : ℤ) ^ 6 * Y ^ 2 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_4rp4 : (b : ℤ) ^ (4 * r + 4) = (b : ℤ) ^ 8 * Y ^ 2 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_6rp4 : (b : ℤ) ^ (6 * r + 4) = (b : ℤ) ^ 10 * Y ^ 3 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_6rp6 : (b : ℤ) ^ (6 * r + 6) = (b : ℤ) ^ 12 * Y ^ 3 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hp_8rp4 : (b : ℤ) ^ (8 * r + 4) = (b : ℤ) ^ 12 * Y ^ 4 := by
    dsimp [Y]; rw [← pow_mul, ← pow_add]; congr 1; omega
  have hb_z : (b : ℤ) = 8 * (r : ℤ) + 6 := by dsimp [b]
  have hcast_sq : ((b ^ 2 : ℕ) : ℤ) = (b : ℤ) ^ 2 := by push_cast; rfl
  have hr1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by
    rw [Nat.cast_sub hr]; simp
  have her1 : (r - 1) + 1 = r := by omega
  have h1d := ofDigits_ap_desc_int (b ^ 2) 12 8 r
  have h1a := ofDigits_ap_asc_int (b ^ 2) 5 8 r
  have h3d := ofDigits_ap_desc_int (b ^ 2) 15 8 (r - 1)
  have h3a := ofDigits_ap_asc_int (b ^ 2) 10 8 (r - 1)
  have h5d := ofDigits_ap_desc_int (b ^ 2) 8 8 r
  have h5a := ofDigits_ap_asc_int (b ^ 2) 9 8 r
  have h7d := ofDigits_ap_desc_int (b ^ 2) 11 8 (r - 1)
  have h7a := ofDigits_ap_asc_int (b ^ 2) 14 8 (r - 1)
  rw [hp_sq_r, hcast_sq] at h1d h5d
  rw [hp_sq_rp1, hp_sq_r, hcast_sq] at h1a h5a
  rw [hp_sq_rm1, hr1, hcast_sq] at h3d h7d
  rw [her1, hp_sq_r, hp_sq_rm1, hr1, hcast_sq] at h3a h7a
  have h1d' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 12 + 8 * (r - 1 - i))) : ℕ) : ℤ) =
        12 * ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 * Y - 1) +
          8 * ((b : ℤ) ^ 2 * Y) - ((b : ℤ) - 6) * (b : ℤ) ^ 2 + ((b : ℤ) - 6) - 8 := by
    rw [h1d]; push_cast; rw [hb_z]; ring
  have h1a' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 5 + 8 * i)) : ℕ) : ℤ) =
        5 * ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 * Y - 1) +
          ((b : ℤ) - 14) * ((b : ℤ) ^ 4 * Y) - ((b : ℤ) - 6) * ((b : ℤ) ^ 2 * Y) + 8 * (b : ℤ) ^ 2 := by
    rw [h1a]; push_cast; rw [hb_z]; ring
  have h3d' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 15 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ) =
        15 * ((b : ℤ) ^ 2 - 1) * (Y - 1) +
          8 * Y - ((b : ℤ) - 14) * (b : ℤ) ^ 2 + ((b : ℤ) - 14) - 8 := by
    rw [h3d]; push_cast; rw [hb_z]; ring
  have h3a' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 10 + 8 * i)) : ℕ) : ℤ) =
        10 * ((b : ℤ) ^ 2 - 1) * (Y - 1) +
          ((b : ℤ) - 22) * ((b : ℤ) ^ 2 * Y) - ((b : ℤ) - 14) * Y + 8 * (b : ℤ) ^ 2 := by
    rw [h3a]; push_cast; rw [hb_z]; ring
  have h5d' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 8 + 8 * (r - 1 - i))) : ℕ) : ℤ) =
        8 * ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 * Y - 1) +
          8 * ((b : ℤ) ^ 2 * Y) - ((b : ℤ) - 6) * (b : ℤ) ^ 2 + ((b : ℤ) - 6) - 8 := by
    rw [h5d]; push_cast; rw [hb_z]; ring
  have h5a' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 9 + 8 * i)) : ℕ) : ℤ) =
        9 * ((b : ℤ) ^ 2 - 1) * ((b : ℤ) ^ 2 * Y - 1) +
          ((b : ℤ) - 14) * ((b : ℤ) ^ 4 * Y) - ((b : ℤ) - 6) * ((b : ℤ) ^ 2 * Y) + 8 * (b : ℤ) ^ 2 := by
    rw [h5a]; push_cast; rw [hb_z]; ring
  have h7d' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 11 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ) =
        11 * ((b : ℤ) ^ 2 - 1) * (Y - 1) +
          8 * Y - ((b : ℤ) - 14) * (b : ℤ) ^ 2 + ((b : ℤ) - 14) - 8 := by
    rw [h7d]; push_cast; rw [hb_z]; ring
  have h7a' :
      ((b : ℤ) ^ 2 - 1) ^ 2 *
          ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 14 + 8 * i)) : ℕ) : ℤ) =
        14 * ((b : ℤ) ^ 2 - 1) * (Y - 1) +
          ((b : ℤ) - 22) * ((b : ℤ) ^ 2 * Y) - ((b : ℤ) - 14) * Y + 8 * (b : ℤ) ^ 2 := by
    rw [h7a]; push_cast; rw [hb_z]; ring
  have hm_int :
      ((b : ℤ) ^ 2 - 1) * (m : ℤ) =
        ((b : ℤ) - 1) * (2 * (b : ℤ) ^ 7 * Y ^ 2 - (b : ℤ) ^ 4 * Y -
          (b : ℤ) ^ 3 * Y - 2 * (b : ℤ)) := by
    dsimp [m]
    rw [Nat.cast_sub (le_of_lt hlt)]
    push_cast
    calc
      ((b : ℤ) ^ 2 - 1) * (2 * (b : ℤ) * (Q : ℤ) - (b : ℤ) ^ (2 * r + 1))
          = ((b : ℤ) - 1) * (2 * (b : ℤ) * ((Q : ℤ) * ((b : ℤ) + 1)) -
              ((b : ℤ) + 1) * (b : ℤ) ^ (2 * r + 1)) := by
            ring
      _ = ((b : ℤ) - 1) * (2 * (b : ℤ) * ((b : ℤ) ^ (4 * r + 2) - 1) -
            ((b : ℤ) + 1) * (b : ℤ) ^ (2 * r + 1)) := by
            rw [hQ_int]
      _ = ((b : ℤ) - 1) * (2 * (b : ℤ) ^ 7 * Y ^ 2 - (b : ℤ) ^ 4 * Y -
            (b : ℤ) ^ 3 * Y - 2 * (b : ℤ)) := by
            rw [hp_4rp2, hp_2rp1]
            ring
  have h_rhs :
      ((b : ℤ) ^ 2 - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
        (((b : ℤ) - 1) * (2 * (b : ℤ) ^ 7 * Y ^ 2 - (b : ℤ) ^ 4 * Y -
            (b : ℤ) ^ 3 * Y - 2 * (b : ℤ))) *
          (((b : ℤ) - 1) * (2 * (b : ℤ) ^ 7 * Y ^ 2 - (b : ℤ) ^ 4 * Y -
            (b : ℤ) ^ 3 * Y - 2 * (b : ℤ)) + ((b : ℤ) ^ 2 - 1)) := by
    have hfac :
        ((b : ℤ) ^ 2 - 1) ^ 2 * ((m * (m + 1) : ℕ) : ℤ) =
          (((b : ℤ) ^ 2 - 1) * (m : ℤ)) * ((((b : ℤ) ^ 2 - 1) * (m : ℤ)) + ((b : ℤ) ^ 2 - 1)) := by
      push_cast; ring
    rw [hfac, hm_int]
  have hc3 : (8 * (r : ℤ) + 3) = (b : ℤ) - 3 := by rw [hb_z]; ring
  have hc2 : (8 * (r : ℤ) + 2) = (b : ℤ) - 4 := by rw [hb_z]; ring
  rw [hof_nat, h_rhs]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hc3, hc2, hp_2rp1, hp_2rp3, hp_4rp1, hp_4rp4, hp_6rp4, hp_6rp6, hp_8rp4]
  calc
    ((b : ℤ) ^ 2 - 1) ^ 2 *
        ((b : ℤ) *
            (((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 12 + 8 * (r - 1 - i))) : ℕ) : ℤ) +
              (b : ℤ) * ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 5 + 8 * i)) : ℕ) : ℤ)) +
          (b : ℤ) ^ 3 * Y * (3 + 3 * (b : ℤ)) +
          (b : ℤ) ^ 5 * Y *
            (((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 15 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ) +
              (b : ℤ) * ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 10 + 8 * i)) : ℕ) : ℤ)) +
          (b : ℤ) ^ 5 * Y ^ 2 * (7 + (b : ℤ) * ((b : ℤ) - 3 + (b : ℤ))) +
          (b : ℤ) ^ 8 * Y ^ 2 *
            (((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 8 + 8 * (r - 1 - i))) : ℕ) : ℤ) +
              (b : ℤ) * ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 9 + 8 * i)) : ℕ) : ℤ)) +
          (b : ℤ) ^ 10 * Y ^ 3 * ((b : ℤ) - 4 + 6 * (b : ℤ)) +
          (b : ℤ) ^ 12 * Y ^ 3 *
            (((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 11 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ) +
              (b : ℤ) * ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 14 + 8 * i)) : ℕ) : ℤ)) +
          (b : ℤ) ^ 12 * Y ^ 4 * 3)
        = (b : ℤ) *
            ((((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 12 + 8 * (r - 1 - i))) : ℕ) : ℤ)) +
              (b : ℤ) * (((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 5 + 8 * i)) : ℕ) : ℤ))) +
          ((b : ℤ) ^ 2 - 1) ^ 2 * ((b : ℤ) ^ 3 * Y) * (3 + 3 * (b : ℤ)) +
          (b : ℤ) ^ 5 * Y *
            ((((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 15 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ)) +
              (b : ℤ) * (((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 10 + 8 * i)) : ℕ) : ℤ))) +
          ((b : ℤ) ^ 2 - 1) ^ 2 * ((b : ℤ) ^ 5 * Y ^ 2) * (7 + (b : ℤ) * (((b : ℤ) - 3) + (b : ℤ))) +
          (b : ℤ) ^ 8 * Y ^ 2 *
            ((((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 8 + 8 * (r - 1 - i))) : ℕ) : ℤ)) +
              (b : ℤ) * (((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range r).map (fun i => 9 + 8 * i)) : ℕ) : ℤ))) +
          ((b : ℤ) ^ 2 - 1) ^ 2 * ((b : ℤ) ^ 10 * Y ^ 3) * (((b : ℤ) - 4) + 6 * (b : ℤ)) +
          (b : ℤ) ^ 12 * Y ^ 3 *
            ((((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 11 + 8 * ((r - 1) - 1 - i))) : ℕ) : ℤ)) +
              (b : ℤ) * (((b : ℤ) ^ 2 - 1) ^ 2 *
                ((Nat.ofDigits (b ^ 2) ((List.range (r - 1)).map (fun i => 14 + 8 * i)) : ℕ) : ℤ))) +
          ((b : ℤ) ^ 2 - 1) ^ 2 * ((b : ℤ) ^ 12 * Y ^ 4) * 3 := by
        ring
    _ = _ := by
        rw [h1d', h1a', h3d', h3a', h5d', h5a', h7d', h7a']
        exact family3_poly (b : ℤ) Y

theorem near_miss_8r6_exact_digits {r : ℕ} (hr : 1 ≤ r) :
    let b := 8 * r + 6
    let Q := (b ^ (4 * r + 2) - 1) / (b + 1)
    let m := 2 * b * Q - b ^ (2 * r + 1)
    Nat.digits b (m * (m + 1)) =
      [0] ++
      (List.range r).flatMap (fun i => [12 + 8 * (r - 1 - i), 5 + 8 * i]) ++
      [3, 3] ++
      (List.range (r - 1)).flatMap (fun i => [15 + 8 * ((r - 1) - 1 - i), 10 + 8 * i]) ++
      [7, 8 * r + 3, 1] ++
      (List.range r).flatMap (fun i => [8 + 8 * (r - 1 - i), 9 + 8 * i]) ++
      [8 * r + 2, 6] ++
      (List.range (r - 1)).flatMap (fun i => [11 + 8 * ((r - 1) - 1 - i), 14 + 8 * i]) ++
      [3] := by
  intro b Q m
  have hof := family3_ofDigits_eq hr
  dsimp only at hof
  rw [← hof]
  have hb1 : 1 < b := by dsimp [b]; omega
  apply Nat.digits_ofDigits b hb1
  · intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hx
    rcases hx with (((((((rfl | ⟨i, hi, rfl | rfl⟩) | (rfl | rfl)) |
      ⟨i, hi, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨i, hi, rfl | rfl⟩) |
      (rfl | rfl)) | ⟨i, hi, rfl | rfl⟩) | rfl <;>
      · dsimp [b]; omega
  · intro hne
    simp

theorem near_miss_8r6_forb0_miss2 {r : ℕ} (hr : 1 ≤ r) :
    let b := 8 * r + 6
    let Q := (b ^ (4 * r + 2) - 1) / (b + 1)
    let m := 2 * b * Q - b ^ (2 * r + 1)
    0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      (∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 2 ∧ d ≠ 4) ∧
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {2, 4} ∧
      (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
  intro b Q m
  have hdig := near_miss_8r6_exact_digits hr
  dsimp only at hdig
  have hm_pos : 0 < m := by
    have hlt := family3_root_bound hr
    dsimp [m, b, Q] at hlt ⊢
    omega
  have hlen : (Nat.digits b (m * (m + 1))).length = b - 1 := by
    rw [hdig]
    simp only [List.length_append, List.length_cons, List.length_nil, length_flatMap_pair]
    dsimp [b]; omega
  have hmem : ∀ d : ℕ, d ∈ Nat.digits b (m * (m + 1)) ↔ d < b - 1 ∧ d ≠ 2 ∧ d ≠ 4 := by
    intro d
    rw [hdig]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range]
    constructor
    · intro hd
      rcases hd with (((((((rfl | ⟨i, hi, rfl | rfl⟩) | (rfl | rfl)) |
        ⟨i, hi, rfl | rfl⟩) | (rfl | rfl | rfl)) | ⟨i, hi, rfl | rfl⟩) |
        (rfl | rfl)) | ⟨i, hi, rfl | rfl⟩) | rfl <;>
        · dsimp [b]; omega
    · rintro ⟨hlt, h2, h4⟩
      dsimp [b] at hlt
      have hmod : d % 8 = 0 ∨ d % 8 = 1 ∨ d % 8 = 2 ∨ d % 8 = 3 ∨
          d % 8 = 4 ∨ d % 8 = 5 ∨ d % 8 = 6 ∨ d % 8 = 7 := by omega
      rcases hmod with h0 | h1 | h2' | h3 | h4' | h5 | h6 | h7
      · by_cases hd0 : d = 0
        · left; left; left; left; left; left; left; left; exact hd0
        · left; left; left; right
          refine ⟨r - 1 - (d / 8 - 1), by omega, Or.inl (by omega)⟩
      · by_cases hd1 : d = 1
        · left; left; left; left; right; right; right; exact hd1
        · left; left; left; right
          refine ⟨(d - 9) / 8, by omega, Or.inr (by omega)⟩
      · by_cases hdt : d = 8 * r + 2
        · left; left; right; left; exact hdt
        · left; left; left; left; left; right
          refine ⟨(d - 10) / 8, by omega, Or.inr (by omega)⟩
      · by_cases hd3 : d = 3
        · right; exact hd3
        · by_cases hdt : d = 8 * r + 3
          · left; left; left; left; right; right; left; exact hdt
          · left; right
            refine ⟨(r - 1) - 1 - ((d - 11) / 8), by omega, Or.inl (by omega)⟩
      · left; left; left; left; left; left; left; right
        refine ⟨r - 1 - ((d - 12) / 8), by omega, Or.inl (by omega)⟩
      · left; left; left; left; left; left; left; right
        refine ⟨(d - 5) / 8, by omega, Or.inr (by omega)⟩
      · by_cases hd6 : d = 6
        · left; left; right; right; exact hd6
        · left; right
          refine ⟨(d - 14) / 8, by omega, Or.inr (by omega)⟩
      · by_cases hd7 : d = 7
        · left; left; left; left; right; left; exact hd7
        · left; left; left; left; left; right
          refine ⟨(r - 1) - 1 - ((d - 15) / 8), by omega, Or.inl (by omega)⟩
  have hforb : b - 1 ∉ Nat.digits b (m * (m + 1)) := by
    intro h
    have ⟨hlt, _, _⟩ := (hmem (b - 1)).mp h
    omega
  have hfinset :
      (Nat.digits b (m * (m + 1))).toFinset = (Finset.range (b - 1)) \ {2, 4} := by
    ext d
    simp only [List.mem_toFinset, Finset.mem_sdiff, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, hmem, not_or]
  have hcard : (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
    rw [hfinset]
    have h := card_range_sdiff_pair (N := b - 1) (a := 2) (c := 4)
      (by dsimp [b]; omega) (by dsimp [b]; omega) (by omega)
    dsimp [b] at h ⊢
    omega
  exact ⟨hm_pos, hlen, hforb, hmem, hfinset, hcard⟩

-- ============================================================================
-- Finite boundary cases: b = 8, b = 10, b = 6
-- ============================================================================

theorem sharp_ceiling_base8 :
    Nat.digits 8 (664 * (664 + 1)) = [0, 3, 3, 6, 3, 5, 1] ∧
      (Nat.digits 8 (664 * (664 + 1))).length = 7 ∧
      7 ∉ Nat.digits 8 (664 * (664 + 1)) ∧
      (Nat.digits 8 (664 * (664 + 1))).toFinset.card = 5 := by
  have hof : Nat.ofDigits 8 [0, 3, 3, 6, 3, 5, 1] = 664 * (664 + 1) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  have hdig : Nat.digits 8 (664 * (664 + 1)) = [0, 3, 3, 6, 3, 5, 1] := by
    rw [← hof]
    apply Nat.digits_ofDigits 8 (by norm_num)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
  refine ⟨hdig, ?_, ?_, ?_⟩
  · rw [hdig]; decide
  · rw [hdig]; decide
  · rw [hdig]; decide

theorem sharp_ceiling_base10 :
    Nat.digits 10 (13220 * (13220 + 1)) = [0, 2, 6, 1, 8, 7, 4, 7, 1] ∧
      (Nat.digits 10 (13220 * (13220 + 1))).length = 9 ∧
      9 ∉ Nat.digits 10 (13220 * (13220 + 1)) ∧
      (Nat.digits 10 (13220 * (13220 + 1))).toFinset.card = 7 := by
  have hof : Nat.ofDigits 10 [0, 2, 6, 1, 8, 7, 4, 7, 1] = 13220 * (13220 + 1) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  have hdig : Nat.digits 10 (13220 * (13220 + 1)) = [0, 2, 6, 1, 8, 7, 4, 7, 1] := by
    rw [← hof]
    apply Nat.digits_ofDigits 10 (by norm_num)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
  refine ⟨hdig, ?_, ?_, ?_⟩
  · rw [hdig]; decide
  · rw [hdig]; decide
  · rw [hdig]; decide

theorem admissible_base6_exact :
    Nat.digits 6 (54 * (54 + 1)) = [0, 3, 4, 1, 2] ∧
      (Nat.digits 6 (54 * (54 + 1))).length = 5 ∧
      5 ∉ Nat.digits 6 (54 * (54 + 1)) ∧
      (Nat.digits 6 (54 * (54 + 1))).toFinset.card = 5 := by
  have hof : Nat.ofDigits 6 [0, 3, 4, 1, 2] = 54 * (54 + 1) := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  have hdig : Nat.digits 6 (54 * (54 + 1)) = [0, 3, 4, 1, 2] := by
    rw [← hof]
    apply Nat.digits_ofDigits 6 (by norm_num)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> norm_num
    · decide
  refine ⟨hdig, ?_, ?_, ?_⟩
  · rw [hdig]; decide
  · rw [hdig]; decide
  · rw [hdig]; decide

-- ============================================================================
-- Master theorems covering 100% of even bases b >= 8 and b >= 6
-- ============================================================================

theorem all_even_bases_sharp_ceiling (b : ℕ) (hb : 8 ≤ b) (heven : b % 2 = 0) :
    ∃ m : ℕ, 0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      (Nat.digits b (m * (m + 1))).toFinset.card = b - 3 := by
  have hmod : b % 4 = 0 ∨ b % 8 = 2 ∨ b % 8 = 6 := by omega
  rcases hmod with h4 | h82 | h86
  · by_cases hb8 : b = 8
    · subst hb8
      have ⟨_, hlen, hforb, hcard⟩ := sharp_ceiling_base8
      exact ⟨664, by norm_num, hlen, hforb, hcard⟩
    · have hr : 3 ≤ b / 4 := by omega
      have hb_eq : b = 4 * (b / 4) := by omega
      rw [hb_eq]
      have ⟨hm, hlen, hforb, _, _, hcard⟩ := sharp_ceiling_h1_4r_forb0_miss2 hr
      exact ⟨_, hm, hlen, hforb, hcard⟩
  · by_cases hb10 : b = 10
    · subst hb10
      have ⟨_, hlen, hforb, hcard⟩ := sharp_ceiling_base10
      exact ⟨13220, by norm_num, hlen, hforb, hcard⟩
    · have hr : 2 ≤ b / 8 := by omega
      have hb_eq : b = 8 * (b / 8) + 2 := by omega
      rw [hb_eq]
      have ⟨hm, hlen, hforb, _, _, hcard⟩ := sharp_ceiling_h3_8r2_forb0_miss2 hr
      exact ⟨_, hm, hlen, hforb, hcard⟩
  · have hr : 1 ≤ b / 8 := by omega
    have hb_eq : b = 8 * (b / 8) + 6 := by omega
    rw [hb_eq]
    have ⟨hm, hlen, hforb, _, _, hcard⟩ := near_miss_8r6_forb0_miss2 hr
    exact ⟨_, hm, hlen, hforb, hcard⟩

theorem all_admissible_even_bases_forb0_card_ge (b : ℕ) (hb : 6 ≤ b) (heven : b % 2 = 0) :
    ∃ m : ℕ, 0 < m ∧
      (Nat.digits b (m * (m + 1))).length = b - 1 ∧
      b - 1 ∉ Nat.digits b (m * (m + 1)) ∧
      b - 3 ≤ (Nat.digits b (m * (m + 1))).toFinset.card := by
  by_cases hb6 : b = 6
  · subst hb6
    have ⟨_, hlen, hforb, hcard⟩ := admissible_base6_exact
    exact ⟨54, by norm_num, hlen, hforb, by omega⟩
  · have hb8 : 8 ≤ b := by omega
    have ⟨m, hm, hlen, hforb, hcard⟩ := all_even_bases_sharp_ceiling b hb8 heven
    exact ⟨m, hm, hlen, hforb, by omega⟩

-- Suite E: Kernel-verified finite witnesses for all 43 admissible bases 4 < n <= 61
-- via pure-Bool pigeonhole and native GMP rfl certificates (witness_cert)

lemma ofDigits_eq_foldr_nat (b : ℕ) :
    ∀ L : List ℕ, Nat.ofDigits b L = L.foldr (fun d acc => d + b * acc) 0
  | [] => rfl
  | d :: tl => by
    rw [Nat.ofDigits_cons, List.foldr_cons, ofDigits_eq_foldr_nat b tl]

lemma witness_cert {n m : ℕ} {L : List ℕ}
    (hn : Nat.ble 2 n = true)
    (hm : Nat.ble 1 m = true)
    (hlen : L.length = n - 1)
    (hcov : (List.range (n - 1)).all (fun d => L.elem d) = true)
    (hlast : (L.getLast? == some 0) = false)
    (heq : L.foldr (fun d acc => d + n * acc) 0 = m * (m + 1)) :
    0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  have hn' : 2 ≤ n := Nat.le_of_ble_eq_true hn
  have hm' : 0 < m := Nat.le_of_ble_eq_true hm
  have hsub : ∀ d ∈ List.range (n - 1), d ∈ L := by
    intro d hd
    exact List.mem_of_elem_eq_true (List.all_eq_true.mp hcov d hd)
  obtain ⟨T, hT⟩ := exists_perm_append_of_nodup_subset List.nodup_range hsub
  have hT_len : T.length = 0 := by
    have hl := hT.length_eq
    rw [hlen, List.length_append, List.length_range] at hl
    omega
  have hT_nil : T = [] := List.eq_nil_of_length_eq_zero hT_len
  rw [hT_nil, List.append_nil] at hT
  have hlast' : L.getLast? ≠ some 0 := by
    intro h
    simp [h] at hlast
  have hof : Nat.ofDigits n L = m * (m + 1) := by
    rw [ofDigits_eq_foldr_nat, heq]
  exact ⟨hm', subpandigital_of_ofDigits hn' hT
    (getLast_ne_zero_of_getLast?_ne_some_zero hlast') hof⟩

private lemma witness_b5 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 5 (m * (m + 1))).Perm (List.range (5 - 1)) :=
  ⟨14, witness_cert (L := [0, 2, 3, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b6 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 6 (m * (m + 1))).Perm (List.range (6 - 1)) :=
  ⟨54, witness_cert (L := [0, 3, 4, 1, 2]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b8 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 8 (m * (m + 1))).Perm (List.range (8 - 1)) :=
  ⟨616, witness_cert (L := [0, 5, 2, 6, 4, 3, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b9 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 9 (m * (m + 1))).Perm (List.range (9 - 1)) :=
  ⟨2251, witness_cert (L := [2, 3, 6, 5, 7, 4, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b10 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 10 (m * (m + 1))).Perm (List.range (10 - 1)) :=
  ⟨12069, witness_cert (L := [0, 3, 8, 2, 7, 6, 5, 4, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b12 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 12 (m * (m + 1))).Perm (List.range (12 - 1)) :=
  ⟨251085, witness_cert (L := [6, 8, 9, 10, 4, 3, 5, 7, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b13 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 13 (m * (m + 1))).Perm (List.range (13 - 1)) :=
  ⟨1348305, witness_cert (L := [6, 3, 10, 9, 11, 4, 8, 7, 5, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b14 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 14 (m * (m + 1))).Perm (List.range (14 - 1)) :=
  ⟨7619403, witness_cert (L := [2, 7, 10, 3, 5, 8, 11, 6, 12, 9, 4, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b16 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 16 (m * (m + 1))).Perm (List.range (16 - 1)) :=
  ⟨269717049, witness_cert (L := [10, 14, 6, 13, 12, 8, 11, 9, 5, 4, 3, 7, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b17 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 17 (m * (m + 1))).Perm (List.range (17 - 1)) :=
  ⟨1698727527, witness_cert (L := [13, 12, 11, 4, 10, 9, 8, 3, 6, 14, 7, 15, 5, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b18 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 18 (m * (m + 1))).Perm (List.range (18 - 1)) :=
  ⟨11061795398, witness_cert (L := [12, 3, 4, 7, 16, 11, 5, 10, 13, 14, 15, 9, 6, 8, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b20 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 20 (m * (m + 1))).Perm (List.range (20 - 1)) :=
  ⟨513383208454, witness_cert (L := [10, 8, 16, 14, 11, 17, 6, 12, 18, 15, 7, 4, 9, 13, 5, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b21 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 21 (m * (m + 1))).Perm (List.range (21 - 1)) :=
  ⟨3648738866370, witness_cert (L := [12, 7, 5, 19, 17, 15, 10, 13, 14, 9, 11, 16, 18, 8, 4, 6, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b22 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 22 (m * (m + 1))).Perm (List.range (22 - 1)) :=
  ⟨26618719297968, witness_cert (L := [20, 8, 17, 7, 12, 11, 19, 18, 9, 13, 10, 14, 5, 15, 16, 6, 4, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b24 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 24 (m * (m + 1))).Perm (List.range (24 - 1)) :=
  ⟨1524495582671125, witness_cert (L := [14, 16, 21, 18, 20, 13, 6, 11, 12, 17, 19, 15, 8, 5, 10, 7, 22, 9, 4, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b25 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 25 (m * (m + 1))).Perm (List.range (25 - 1)) :=
  ⟨11941193897016731, witness_cert (L := [17, 23, 8, 20, 12, 10, 18, 16, 21, 9, 19, 15, 6, 11, 22, 14, 13, 7, 5, 4, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b26 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 26 (m * (m + 1))).Perm (List.range (26 - 1)) :=
  ⟨95646328137582724, witness_cert (L := [20, 22, 19, 15, 16, 8, 9, 24, 12, 18, 10, 14, 23, 17, 6, 11, 21, 13, 7, 5, 4, 2, 3, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b28 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 28 (m * (m + 1))).Perm (List.range (28 - 1)) :=
  ⟨6510865478836888683, witness_cert (L := [12, 14, 13, 9, 24, 19, 25, 8, 15, 10, 23, 22, 17, 7, 18, 21, 20, 26, 16, 11, 6, 5, 4, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b29 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 29 (m * (m + 1))).Perm (List.range (29 - 1)) :=
  ⟨58045193287363415497, witness_cert (L := [16, 11, 14, 20, 27, 12, 10, 15, 19, 26, 22, 18, 23, 21, 13, 25, 24, 8, 17, 9, 7, 6, 5, 4, 2, 0, 3, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b30 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 30 (m * (m + 1))).Perm (List.range (30 - 1)) :=
  ⟨494009834859484622033, witness_cert (L := [12, 27, 7, 14, 19, 23, 11, 18, 21, 26, 17, 24, 13, 28, 15, 16, 25, 20, 9, 22, 10, 8, 6, 5, 4, 3, 0, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b32 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 32 (m * (m + 1))).Perm (List.range (32 - 1)) :=
  ⟨37817609915967014967822, witness_cert (L := [18, 22, 28, 29, 24, 25, 27, 26, 21, 10, 19, 12, 13, 20, 16, 11, 30, 15, 23, 14, 9, 17, 8, 7, 6, 5, 4, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b33 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 33 (m * (m + 1))).Perm (List.range (33 - 1)) :=
  ⟨359643424069587324564559, witness_cert (L := [17, 26, 11, 12, 23, 21, 19, 31, 14, 27, 9, 25, 10, 29, 28, 24, 22, 15, 16, 13, 18, 30, 20, 8, 7, 6, 5, 4, 2, 0, 3, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b34 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 34 (m * (m + 1))).Perm (List.range (34 - 1)) :=
  ⟨4672910399608242357519954, witness_cert (L := [30, 18, 19, 9, 24, 14, 23, 17, 25, 16, 13, 22, 12, 28, 26, 32, 11, 29, 10, 20, 31, 27, 21, 15, 8, 7, 6, 4, 3, 1, 0, 5, 2]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b36 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 36 (m * (m + 1))).Perm (List.range (36 - 1)) :=
  ⟨294685825128218838374880609, witness_cert (L := [18, 24, 27, 12, 29, 32, 21, 20, 30, 33, 19, 22, 17, 16, 31, 11, 34, 23, 25, 13, 15, 14, 28, 26, 10, 9, 8, 7, 6, 5, 4, 0, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b37 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 37 (m * (m + 1))).Perm (List.range (37 - 1)) :=
  ⟨2778821485814050750391114070, witness_cert (L := [13, 15, 12, 14, 34, 20, 31, 29, 11, 27, 32, 26, 19, 9, 30, 28, 23, 24, 25, 21, 22, 33, 16, 18, 35, 10, 8, 7, 6, 4, 17, 5, 3, 2, 0, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b38 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 38 (m * (m + 1))).Perm (List.range (38 - 1)) :=
  ⟨39894680170262882120126069569, witness_cert (L := [18, 36, 8, 13, 30, 31, 23, 21, 26, 10, 22, 9, 32, 16, 33, 28, 14, 27, 3, 7, 12, 1, 17, 4, 24, 20, 35, 25, 0, 11, 15, 34, 29, 19, 6, 5, 2]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b40 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 40 (m * (m + 1))).Perm (List.range (40 - 1)) :=
  ⟨2819260584041025712381798766736, witness_cert (L := [32, 30, 27, 14, 37, 23, 13, 31, 36, 22, 33, 18, 17, 0, 16, 38, 15, 21, 19, 20, 28, 12, 35, 24, 25, 29, 26, 34, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b41 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 41 (m * (m + 1))).Perm (List.range (41 - 1)) :=
  ⟨40537751165194709143810112300604, witness_cert (L := [26, 0, 38, 22, 34, 23, 1, 25, 37, 28, 14, 20, 36, 21, 29, 35, 16, 17, 18, 19, 30, 31, 39, 32, 33, 24, 15, 27, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b42 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 42 (m * (m + 1))).Perm (List.range (42 - 1)) :=
  ⟨298848610994687805547436011058937, witness_cert (L := [30, 18, 36, 25, 24, 15, 12, 22, 32, 29, 28, 27, 17, 14, 34, 31, 38, 35, 19, 20, 21, 39, 0, 16, 23, 40, 33, 37, 26, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b44 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 44 (m * (m + 1))).Perm (List.range (44 - 1)) :=
  ⟨102289450838589681890505576976692880, witness_cert (L := [24, 2, 34, 4, 27, 10, 11, 30, 19, 22, 23, 1, 6, 12, 37, 18, 42, 17, 40, 35, 36, 5, 25, 31, 21, 15, 39, 33, 0, 29, 3, 8, 7, 16, 14, 32, 28, 20, 13, 41, 26, 38, 9]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b45 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 45 (m * (m + 1))).Perm (List.range (45 - 1)) :=
  ⟨400206271430421106769797344874655402, witness_cert (L := [21, 8, 5, 38, 42, 29, 12, 32, 6, 40, 36, 30, 16, 35, 34, 23, 15, 31, 25, 22, 7, 9, 17, 18, 2, 26, 14, 33, 43, 19, 39, 0, 4, 3, 24, 11, 10, 20, 41, 28, 27, 37, 13, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b46 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 46 (m * (m + 1))).Perm (List.range (46 - 1)) :=
  ⟨3892401353494848749601607780305614139, witness_cert (L := [18, 29, 33, 19, 44, 27, 21, 22, 26, 41, 32, 30, 25, 31, 39, 37, 12, 16, 36, 24, 23, 14, 42, 17, 15, 43, 34, 40, 0, 38, 20, 35, 28, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b48 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 48 (m * (m + 1))).Perm (List.range (48 - 1)) :=
  ⟨476093047130745030232235753342687646021, witness_cert (L := [30, 20, 26, 34, 38, 14, 44, 12, 41, 39, 25, 0, 45, 43, 40, 29, 27, 36, 32, 33, 21, 23, 22, 35, 28, 42, 46, 19, 31, 37, 15, 18, 24, 17, 16, 13, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b49 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 49 (m * (m + 1))).Perm (List.range (49 - 1)) :=
  ⟨26380545906180152660884214418087275388071, witness_cert (L := [21, 5, 8, 34, 27, 12, 4, 44, 3, 35, 37, 46, 26, 23, 38, 19, 42, 30, 7, 22, 24, 14, 41, 6, 47, 39, 40, 31, 9, 13, 11, 29, 45, 20, 18, 28, 1, 36, 33, 43, 16, 2, 0, 10, 32, 17, 15, 25]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b50 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 50 (m * (m + 1))).Perm (List.range (50 - 1)) :=
  ⟨115560025584941007653065853842172592267781, witness_cert (L := [42, 34, 22, 23, 10, 25, 13, 48, 12, 4, 26, 35, 19, 45, 40, 30, 0, 27, 31, 17, 14, 21, 36, 44, 18, 8, 16, 28, 32, 5, 46, 38, 9, 7, 41, 1, 39, 29, 20, 11, 2, 43, 33, 24, 15, 6, 47, 37, 3]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b52 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 52 (m * (m + 1))).Perm (List.range (52 - 1)) :=
  ⟨44553255965043640487896641217763077502012496, witness_cert (L := [28, 13, 21, 19, 5, 7, 44, 17, 8, 9, 39, 2, 35, 43, 14, 16, 49, 41, 38, 11, 0, 32, 20, 12, 4, 22, 36, 33, 48, 30, 27, 40, 46, 25, 47, 3, 24, 29, 37, 45, 1, 10, 18, 26, 34, 42, 50, 6, 15, 23, 31]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b53 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 53 (m * (m + 1))).Perm (List.range (53 - 1)) :=
  ⟨575789697074710723018427896700528790911860574, witness_cert (L := [49, 40, 7, 5, 16, 22, 31, 19, 11, 28, 0, 4, 20, 3, 30, 9, 15, 37, 21, 42, 25, 26, 27, 10, 39, 48, 50, 43, 36, 34, 14, 44, 13, 33, 45, 51, 1, 41, 29, 2, 18, 17, 6, 32, 47, 46, 35, 8, 24, 23, 12, 38]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b54 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 54 (m * (m + 1))).Perm (List.range (54 - 1)) :=
  ⟨7860563594509333756688400011808619805358874024, witness_cert (L := [2, 21, 44, 41, 19, 36, 11, 28, 27, 39, 0, 45, 3, 15, 9, 5, 40, 17, 49, 23, 13, 48, 24, 20, 16, 12, 8, 37, 33, 25, 52, 29, 43, 32, 31, 4, 7, 35, 47, 51, 1, 6, 10, 14, 18, 22, 26, 30, 34, 38, 42, 46, 50]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b56 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 56 (m * (m + 1))).Perm (List.range (56 - 1)) :=
  ⟨161771520204812896814066320803188689859454441935, witness_cert (L := [40, 31, 41, 23, 25, 34, 20, 35, 43, 0, 28, 33, 30, 24, 18, 39, 29, 19, 54, 36, 52, 51, 49, 44, 45, 46, 47, 48, 42, 38, 53, 37, 17, 50, 32, 27, 26, 21, 22, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b57 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 57 (m * (m + 1))).Perm (List.range (57 - 1)) :=
  ⟨7563206004031317898219207420462860808903020144531, witness_cert (L := [42, 8, 7, 54, 14, 9, 31, 2, 49, 44, 33, 55, 52, 3, 13, 41, 46, 48, 50, 51, 11, 45, 35, 36, 37, 38, 39, 40, 6, 53, 10, 47, 12, 0, 34, 43, 5, 4, 1, 32, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b58 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 58 (m * (m + 1))).Perm (List.range (58 - 1)) :=
  ⟨57542410446244855555799562582022278048468286141386, witness_cert (L := [30, 42, 47, 36, 11, 41, 54, 27, 9, 43, 35, 17, 52, 37, 39, 55, 12, 48, 6, 31, 23, 15, 14, 20, 26, 32, 38, 44, 2, 29, 8, 3, 45, 50, 24, 0, 18, 51, 21, 33, 25, 19, 13, 7, 1, 53, 46, 40, 34, 28, 22, 16, 10, 4, 56, 49, 5]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b60 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 60 (m * (m + 1))).Perm (List.range (60 - 1)) :=
  ⟨12177800662582769714818169491525318829673201158864372, witness_cert (L := [36, 12, 5, 15, 41, 37, 34, 44, 4, 0, 25, 40, 56, 7, 6, 29, 38, 58, 28, 47, 11, 26, 42, 3, 33, 2, 32, 1, 31, 45, 13, 16, 27, 9, 43, 35, 8, 14, 30, 39, 57, 46, 17, 48, 18, 49, 19, 50, 20, 51, 21, 52, 22, 53, 23, 54, 24, 55, 10]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_b61 :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits 61 (m * (m + 1))).Perm (List.range (61 - 1)) :=
  ⟨139146291456759343593829385490544257447058331985693389, witness_cert (L := [40, 34, 6, 45, 23, 26, 5, 18, 0, 22, 43, 27, 21, 44, 48, 16, 38, 56, 55, 39, 3, 29, 15, 4, 54, 42, 31, 20, 9, 59, 33, 28, 12, 17, 32, 10, 37, 11, 53, 50, 49, 51, 1, 13, 24, 35, 46, 57, 7, 19, 30, 41, 52, 2, 14, 25, 36, 47, 58, 8]) rfl rfl rfl rfl rfl rfl⟩

private lemma witness_5_to_24 (n : ℕ) (hlo : 4 < n) (hhi : n ≤ 24) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  interval_cases n
  · exact witness_b5
  · exact witness_b6
  · omega
  · exact witness_b8
  · exact witness_b9
  · exact witness_b10
  · omega
  · exact witness_b12
  · exact witness_b13
  · exact witness_b14
  · omega
  · exact witness_b16
  · exact witness_b17
  · exact witness_b18
  · omega
  · exact witness_b20
  · exact witness_b21
  · exact witness_b22
  · omega
  · exact witness_b24

private lemma witness_25_to_44 (n : ℕ) (hlo : 25 ≤ n) (hhi : n ≤ 44) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  interval_cases n
  · exact witness_b25
  · exact witness_b26
  · omega
  · exact witness_b28
  · exact witness_b29
  · exact witness_b30
  · omega
  · exact witness_b32
  · exact witness_b33
  · exact witness_b34
  · omega
  · exact witness_b36
  · exact witness_b37
  · exact witness_b38
  · omega
  · exact witness_b40
  · exact witness_b41
  · exact witness_b42
  · omega
  · exact witness_b44

private lemma witness_45_to_61 (n : ℕ) (hlo : 45 ≤ n) (hhi : n ≤ 61) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  interval_cases n
  · exact witness_b45
  · exact witness_b46
  · omega
  · exact witness_b48
  · exact witness_b49
  · exact witness_b50
  · omega
  · exact witness_b52
  · exact witness_b53
  · exact witness_b54
  · omega
  · exact witness_b56
  · exact witness_b57
  · exact witness_b58
  · omega
  · exact witness_b60
  · exact witness_b61

lemma witness_5_to_61 (n : ℕ) (hlo : 4 < n) (hhi : n ≤ 61) (hmod : n % 4 ≠ 3) :
    ∃ m : ℕ, 0 < m ∧ (Nat.digits n (m * (m + 1))).Perm (List.range (n - 1)) := by
  by_cases h24 : n ≤ 24
  · exact witness_5_to_24 n hlo h24 hmod
  · by_cases h44 : n ≤ 44
    · exact witness_25_to_44 n (by omega) h44 hmod
    · exact witness_45_to_61 n (by omega) hhi hmod

-- ============================================================================
-- Expansion slot: additional large-base witnesses (b >= 62) can be inserted
-- below using witness_cert and wired into main once a contiguous block closes.
-- ============================================================================

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a382054.main := by
  intro h1 h2 h3 n hlo hmod
  by_cases hle : n ≤ 61
  · exact witness_5_to_61 n hlo hle hmod
  · have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 := by omega
    rcases hrem with hr0 | hr1 | hr2
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r := ⟨n / 4, by omega⟩
      obtain ⟨L, hperm, hlast, hsq⟩ := h1 r (by omega)
      exact witness_of_square_ofDigits hlo hperm hlast hsq
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r + 1 := ⟨n / 4, by omega⟩
      obtain ⟨L, hperm, hlast, hsq⟩ := h2 r (by omega)
      exact witness_of_square_ofDigits hlo hperm hlast hsq
    · obtain ⟨r, rfl⟩ : ∃ r : ℕ, n = 4 * r + 2 := ⟨n / 4, by omega⟩
      have hsub : 4 * r + 2 - 1 = 4 * r + 1 := rfl
      obtain ⟨L, hperm, hlast, hsq⟩ := h3 r (by omega)
      rw [← hsub] at hperm
      exact witness_of_square_ofDigits hlo hperm hlast hsq

end OMA.R_oeis_a382054_R3
