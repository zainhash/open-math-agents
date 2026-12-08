import OMAReductions.R_mo_234062_R1

-- Reduction mo-234062.R1.H1.R1 of step mo-234062.R1.H1
-- Credit: @zainhash

namespace OMA.R_mo_234062_R1_H1_R1

open Finset OMA.S_mo_234062

-- Positivity of the Fejer kernel propagated into a disk by its radial Fourier modes.
def H1 : Prop := ∀ (n : ℕ) (r : ℝ) (z : ℂ), 2 ≤ n → 0 < r → r ≤ 1 → ‖z‖ ≤ r →
  let C (k : ℕ) (s : ℝ) := ∑ q ∈ range (n-k),
    ((n-1).choose q : ℝ) * ((n-1).choose (k+q) : ℝ) * s^(n-1-k-q)
  0 ≤ ∑ i : Fin n, ∑ j : Fin n,
    let k := Nat.dist (i : ℕ) (j : ℕ)
    (C k (Complex.normSq z) / C k (r^2)) * ((z/(r : ℂ))^k).re

-- The most distant original point can be chosen to be most distant after reciprocal folding.
def H2 : Prop := ∀ (n : ℕ), 4 ≤ n → ∀ a : Fin n → ℂ,
  (∀ k : ℕ, 1 ≤ k → k < n → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
  let s := fun j => Complex.normSq (a j)
  let f := fun j => if s j ≤ 1 then s j else (s j)⁻¹
  ∃ i, (∀ j, s j ≤ s i) ∧ (∀ j, f j ≤ f i)

lemma coefficient_reciprocal {n k : ℕ} (hk : k < n) {s : ℂ} (hs : s ≠ 0) :
    let C (r : ℂ) := ∑ q ∈ range (n-k),
      ((n-1).choose q : ℂ) * ((n-1).choose (k+q) : ℂ) * r^(n-1-k-q)
    s^(n-1-k) * C s⁻¹ = C s := by
  let term (q : ℕ) := ((n-1).choose q : ℂ) * ((n-1).choose (k+q) : ℂ) * s^(n-1-k-q)
  dsimp only
  rw [mul_sum, ← sum_range_reflect term (n-k)]
  apply sum_congr rfl
  intro q hq
  have hq' := mem_range.mp hq
  have hc₁ : (n-1).choose (n-k-1-q) = (n-1).choose (k+q) := by
    rw [show n-k-1-q = n-1-(k+q) by omega, Nat.choose_symm (by omega)]
  have hc₂ : (n-1).choose (k+(n-k-1-q)) = (n-1).choose q := by
    rw [show k+(n-k-1-q) = n-1-q by omega, Nat.choose_symm (by omega)]
  have hexp : n-1-k-(n-k-1-q) = q := by omega
  have hp : s^(n-1-k) * (s⁻¹)^(n-1-k-q) = s^q := by
    have hsplit : s^(n-1-k) = s^q * s^(n-1-k-q) := by
      rw [← pow_add, show q + (n-1-k-q) = n-1-k by omega]
    rw [inv_pow, ← div_eq_mul_inv, hsplit, mul_div_cancel_right₀ _ (pow_ne_zero _ hs)]
  dsimp only [term]
  rw [hc₁, hc₂, hexp, ← hp]
  ring

lemma folding_radius (z : ℂ) :
    let s := Complex.normSq z
    let b := if s ≤ 1 then z else z / (s : ℂ)
    Complex.normSq b = if s ≤ 1 then s else s⁻¹ := by
  dsimp only
  split_ifs with h
  · rfl
  · rw [Complex.normSq_div, Complex.normSq_ofReal, div_mul_eq_div_div, div_self, one_div]
    exact (by linarith : 0 < Complex.normSq z).ne'

lemma folding_term {n k : ℕ} (hk : k < n) (z : ℂ) :
    let s := Complex.normSq z
    let b := if s ≤ 1 then z else z / (s : ℂ)
    let w : ℝ := if s ≤ 1 then 1 else s^(n-1)
    let C (r : ℂ) := ∑ q ∈ range (n-k),
      ((n-1).choose q : ℂ) * ((n-1).choose (k+q) : ℂ) * r^(n-1-k-q)
    C (s : ℂ) * z^k = (w : ℂ) * C (Complex.normSq b : ℂ) * b^k := by
  let s := Complex.normSq z
  let b := if s ≤ 1 then z else z / (s : ℂ)
  let w : ℝ := if s ≤ 1 then 1 else s^(n-1)
  let C (r : ℂ) := ∑ q ∈ range (n-k),
    ((n-1).choose q : ℂ) * ((n-1).choose (k+q) : ℂ) * r^(n-1-k-q)
  change C (s : ℂ) * z^k = (w : ℂ) * C (Complex.normSq b : ℂ) * b^k
  have h := folding_radius z
  change Complex.normSq b = if s ≤ 1 then s else s⁻¹ at h
  rw [h]
  dsimp only [b, w]
  split_ifs with hs
  · simp
  · have hne : (s : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < s).ne'
    have he : (s : ℂ)^(n-1) = (s : ℂ)^(n-1-k) * (s : ℂ)^k := by
      rw [← pow_add, show n-1-k+k = n-1 by omega]
    have hx := coefficient_reciprocal hk hne
    change (s : ℂ)^(n-1-k) * C (s : ℂ)⁻¹ = C (s : ℂ) at hx
    push_cast
    rw [div_pow, he, ← hx]
    field_simp

lemma folded_zero (z : ℂ) :
    (if Complex.normSq z ≤ 1 then z else z/(Complex.normSq z : ℂ)) = 0 ↔ z = 0 := by
  split_ifs
  · rfl
  · simp [div_eq_zero_iff]

lemma constant_mode_strictMonoOn {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (fun s : ℝ => ∑ q ∈ range n,
      ((n-1).choose q : ℝ) * ((n-1).choose q : ℝ) * s^(n-1-q)) (Set.Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  apply sum_lt_sum
  · intro q _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le _) (by positivity)
  · refine ⟨0, mem_range.mpr (by omega), ?_⟩
    simpa using pow_lt_pow_left₀ hxy hx (show n-1 ≠ 0 by omega)

theorem main : H1 → H2 → OMA.R_mo_234062_R1.H1 := by
  classical
  intro hkernel hpivot n hn a hm
  obtain ⟨p, hmax, hfoldMax⟩ := hpivot n hn a hm
  let s := fun j => Complex.normSq (a j)
  let b := fun j => if s j ≤ 1 then a j else a j/(s j : ℂ)
  let w : Fin n → ℝ := fun j => if s j ≤ 1 then 1 else (s j)^(n-1)
  let C (k : ℕ) (x : ℝ) := ∑ q ∈ range (n-k),
    ((n-1).choose q : ℝ) * ((n-1).choose (k+q) : ℝ) * x^(n-1-k-q)
  have hfold (j : Fin n) : Complex.normSq (b j) = if s j ≤ 1 then s j else (s j)⁻¹ :=
    folding_radius (a j)
  have hw (j : Fin n) : 0 < w j := by
    dsimp only [w]
    split_ifs with hs
    · norm_num
    · exact pow_pos (by linarith) _
  have hbMax (j : Fin n) : Complex.normSq (b j) ≤ Complex.normSq (b p) := by
    rw [hfold, hfold]
    exact hfoldMax j
  let r := ‖b p‖
  have hr_sq : r^2 = Complex.normSq (b p) := Complex.sq_norm _
  have hr_nonneg : 0 ≤ r := norm_nonneg _
  rcases hr_nonneg.eq_or_lt with hr | hr
  · left
    intro j
    apply (folded_zero (a j)).mp
    change b j = 0
    apply Complex.normSq_eq_zero.mp
    exact le_antisymm ((hbMax j).trans_eq (by rw [← hr_sq, ← hr]; norm_num))
      (Complex.normSq_nonneg _)
  have hr_one : r ≤ 1 := by
    apply (pow_le_pow_iff_left₀ hr.le zero_le_one (show (2:ℕ) ≠ 0 by decide)).mp
    rw [hr_sq, hfold, one_pow]
    split_ifs with h
    · exact h
    · exact (inv_le_one₀ (by linarith : 0 < s p)).mpr (by linarith)
  let u : ℂ := star (b p) / (r : ℂ)
  let z := fun j => b j * u
  have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : Complex.normSq u = 1 := by
    dsimp only [u]
    rw [Complex.normSq_div, Complex.star_def, Complex.normSq_conj, Complex.normSq_ofReal, ← hr_sq, sq]
    exact div_self (mul_ne_zero hr.ne' hr.ne')
  have hz (j : Fin n) : Complex.normSq (z j) = Complex.normSq (b j) := by
    dsimp only [z]
    rw [Complex.normSq_mul, hu, mul_one]
  have hzp : z p = (r : ℂ) := by
    dsimp only [z, u]
    rw [← mul_div_assoc, Complex.star_def, Complex.mul_conj, ← hr_sq]
    push_cast
    field_simp
  have hzr (j : Fin n) : ‖z j‖ ≤ r := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) hr.le (show (2:ℕ) ≠ 0 by decide)).mp
    rw [Complex.sq_norm, hz, hr_sq]
    exact hbMax j
  have hfold_term (j : Fin n) (k : ℕ) (hk : k < n) :
      (C k (s j) : ℂ) * (a j)^k = (w j : ℂ) * (C k (Complex.normSq (b j)) : ℂ) * (b j)^k := by
    dsimp only [C]
    push_cast
    exact folding_term hk (a j)
  have hmass (j : Fin n) : w j * C 0 (Complex.normSq (b j)) = C 0 (s j) := by
    have h := (hfold_term j 0 (by omega)).symm
    simp only [pow_zero, mul_one] at h
    exact_mod_cast h
  have hzero (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
      ∑ j, (w j : ℂ) * (C k (Complex.normSq (b j)) : ℂ) * (b j)^k = 0 := by
    have hh := hm k hk hkn
    unfold moment at hh
    calc
      _ = ∑ j, (C k (s j) : ℂ) * (a j)^k := sum_congr rfl fun j _ => (hfold_term j k hkn).symm
      _ = 0 := by
        dsimp only [C, s]
        push_cast
        simpa only [sum_mul] using hh
  let L (k : ℕ) (j : Fin n) := C k (Complex.normSq (z j)) / C k (r^2) * ((z j/(r : ℂ))^k).re
  let V (j : Fin n) := w j * ∑ i : Fin n, ∑ l : Fin n, L (Nat.dist (i : ℕ) (l : ℕ)) j
  have hV_nonneg (j : Fin n) : 0 ≤ V j := by
    exact mul_nonneg (hw j).le (hkernel n r (z j) (by omega) hr hr_one (hzr j))
  have C_pos (k : ℕ) (hk : k < n) : 0 < C k (r^2) :=
    OMA.R_mo_234062_R1.coeff_pos hk _ (sq_nonneg r)
  have hdist (i l : Fin n) : Nat.dist (i : ℕ) (l : ℕ) < n := by
    have hi := i.isLt
    have hl := l.isLt
    unfold Nat.dist
    omega
  have hLp (k : ℕ) (hk : k < n) : L k p = 1 := by
    dsimp only [L]
    rw [hzp, div_self hr_ne, one_pow, Complex.one_re, Complex.normSq_ofReal, ← sq,
      div_self (C_pos k hk).ne', mul_one]
  have hVp : V p = w p * (n : ℝ)^2 := by
    simp [V, hLp, hdist, Finset.sum_const, pow_two]
  have hL_zero (k : ℕ) (hk : 1 ≤ k) (hkn : k < n) : ∑ j, w j * L k j = 0 := by
    have hcomplex : ∑ j, (w j : ℂ) * (↑(C k (Complex.normSq (z j)) / C k (r^2)) : ℂ) *
        (z j/(r : ℂ))^k = 0 := by
      calc
        _ = ∑ j, ((C k (r^2) : ℂ)⁻¹ * (u/(r : ℂ))^k) *
            ((w j : ℂ) * (C k (Complex.normSq (b j)) : ℂ) * (b j)^k) := by
          apply sum_congr rfl
          intro j _
          rw [hz]
          dsimp only [z]
          push_cast
          simp only [div_eq_mul_inv, mul_pow]
          ring
        _ = 0 := by rw [← mul_sum, hzero k hk hkn, mul_zero]
    have h := congrArg Complex.re hcomplex
    simpa [L, Complex.re_sum, Complex.re_ofReal_mul, ← Complex.ofReal_mul, mul_assoc] using h
  let M := ∑ j, C 0 (s j) / C 0 (r^2)
  have hL_mass : ∑ j, w j * L 0 j = M := by
    apply sum_congr rfl
    intro j _
    dsimp only [L]
    rw [hz, pow_zero, Complex.one_re, mul_one, ← mul_div_assoc, hmass]
  have hsum : ∑ j, V j = (n : ℝ) * M := by
    calc
      _ = ∑ i : Fin n, ∑ l : Fin n, ∑ j, w j * L (Nat.dist (i : ℕ) (l : ℕ)) j := by
        simp only [V, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = ∑ i : Fin n, ∑ l : Fin n, if i = l then M else 0 := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        split_ifs with h
        · subst l
          simpa [Nat.dist] using hL_mass
        · have hd : Nat.dist (i : ℕ) (l : ℕ) ≠ 0 := by
            intro h0
            exact h (Fin.ext (Nat.eq_of_dist_eq_zero h0))
          exact hL_zero _ (Nat.one_le_iff_ne_zero.mpr hd) (hdist i l)
      _ = (n : ℝ) * M := by simp [Finset.sum_const]
  have hbound : (n : ℝ) * (w p) ≤ M := by
    have he : V p ≤ ∑ j, V j := single_le_sum (fun j _ => hV_nonneg j) (mem_univ p)
    rw [hVp, hsum] at he
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    apply le_of_mul_le_mul_left (a := (n : ℝ)) _ hn_pos
    simpa [pow_two, mul_left_comm, mul_comm, mul_assoc] using he
  have hmp : C 0 (s p) / C 0 (r^2) = w p := by
    rw [← hmass p, ← hr_sq, mul_div_assoc, div_self (C_pos 0 (by omega)).ne', mul_one]
  have hmono : StrictMonoOn (C 0) (Set.Ici 0) := by
    simpa [C] using constant_mode_strictMonoOn (n := n) (by omega)
  have hs_eq (j : Fin n) : s j = s p := by
    by_contra hne
    have hj : s j < s p := lt_of_le_of_ne (hmax j) hne
    have hratio (l : Fin n) : C 0 (s l) / C 0 (r^2) ≤ w p := by
      rw [← hmp]
      apply div_le_div_of_nonneg_right _ (C_pos 0 (by omega)).le
      exact hmono.monotoneOn (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (hmax l)
    have hstrict : C 0 (s j) / C 0 (r^2) < w p := by
      rw [← hmp]
      apply div_lt_div_of_pos_right _ (C_pos 0 (by omega))
      exact hmono (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hj
    have hlt : M < ∑ _ : Fin n, w p := sum_lt_sum (fun l _ => hratio l) ⟨j, mem_univ j, hstrict⟩
    have : M < (n : ℝ) * w p := by simpa [Finset.sum_const] using hlt
    exact (not_lt_of_ge hbound) this
  have hsp : 0 < s p := by
    by_contra! hle
    have he : s p = 0 := le_antisymm hle (Complex.normSq_nonneg _)
    have hzero : a p = 0 := Complex.normSq_eq_zero.mp he
    have hb : b p = 0 := (folded_zero (a p)).mpr hzero
    have : r = 0 := by dsimp only [r]; simp [hb]
    exact hr.ne' this
  right
  exact ⟨s p, hsp, fun j => Or.inl (hs_eq j)⟩

end OMA.R_mo_234062_R1_H1_R1
