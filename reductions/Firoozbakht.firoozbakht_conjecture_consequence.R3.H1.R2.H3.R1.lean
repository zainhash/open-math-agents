import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R2.H3.R1 of step Firoozbakht.firoozbakht_conjecture_consequence.R3.H1.R2.H3
-- Credit: @zainhash

/-! The Turing integral and sign data for the finite zeta-zero verification. -/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1

open Real Set MeasureTheory

/-- Turing's bound at the exact phase, together with a pointwise Stirling remainder. -/
def H1 : Prop :=
  ∃ phaseCount : ℝ → ℝ,
    ContinuousOn phaseCount (Set.Ici 600) ∧
    (∀ t : ℝ, 600 ≤ t →
      |phaseCount t - ((t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t)) / π + 1)|
        ≤ t ^ (-2 : ℤ)) ∧
    ∀ a b : ℝ, 600 ≤ a → a < b →
      |∫ t in a..b,
        (∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ)
          else (0 : ℝ)) - phaseCount t| ≤ 2067 / 1000 + 59 / 1000 * log b

/-- The trigonometric sums at a fixed table of dyadic sample heights.
The correction term and the rational checks on the table are proved below. -/
def H2 : Prop :=
  let offsets : List ℕ := [
      0, 3, 10, 19, 25, 32, 40, 49, 52, 58, 67, 75, 78, 85, 92, 98, 105, 110, 117, 122,
      137, 143, 148, 156, 166, 171, 175, 178, 188, 199, 202, 211, 217, 221, 232, 234, 242,
      250, 257, 265, 272, 273, 282, 287, 299, 308, 314, 321, 329, 333, 345, 347, 353, 357,
      367, 371, 380, 387, 392, 396, 410, 417, 420, 425, 435, 442, 450, 461, 464, 471, 474,
      480, 491, 498, 504, 515, 520, 523, 530, 535, 543, 550, 556, 561, 569, 584, 586]
  ∀ i : Fin 87,
    let t : ℝ := 15000000 + (offsets.getD i 0 : ℝ) / 16
    1 / 20 < (-1 : ℝ) ^ (32672085 + (i : ℕ)) *
      (2 * ∑ n ∈ Finset.Icc (1 : ℕ) 1545,
        cos (t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t) - t * log n) / √n)

/-- The first half of the low punctured block, ending at the shared dyadic sample. -/
def H3 : Prop :=
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 5064 → τ i < τ (i+1)) ∧ τ 0 = 200 ∧
 τ 5064 = 714329/128 ∧
 ∀ i : ℕ, i < 5064 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(0+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (0+i) % 2) ∈ ([(69133301/65536,0), (87105469/65536,1), (129579248/65536,1), (281331107/65536,0), (300790398/65536,0), (327050637/65536,1), (342702182/65536,0)] : List (ℚ × ℕ))
/-- The rest of the low punctured block, with its original parity offset. -/
def H4 : Prop :=
  ∃ τ : ℕ → ℚ, (∀ i : ℕ, i < 5062 → τ i < τ (i+1)) ∧ τ 0 = 714329/128 ∧
 τ 5062 = 2573599/256 ∧
 ∀ i : ℕ, i < 5062 →
 (let t : ℝ := (τ i : ℝ)
 let a : ℝ := √(t/(2*π))
 let p : ℝ := a - ⌊a⌋₊
 5 * t^(-(3/4:ℝ)) < (-1:ℝ)^(5064+i) *
 (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
 cos (t/2*log (t/(2*π)) - t/2 - π/8 + 1/(48*t) - t*log n) / √n
 + (-1)^(⌊a⌋₊+1) * (t/(2*π))^(-(1/4:ℝ)) * (cos (2*π*(p^2 - p - 1/16)) / cos (2*π*p))))
 ∨ (τ i, (5064+i) % 2) ∈ ([(459085044/65536,0)] : List (ℚ × ℕ))

lemma integrated_phase_error {f : ℝ → ℝ} {a b : ℝ} (ha : 600 ≤ a) (hab : a < b)
    (hf : IntervalIntegrable f volume a b)
    (h : ∀ t ∈ Set.Icc a b, |f t| ≤ t ^ (-2 : ℤ)) :
    |∫ t in a..b, f t| ≤ 1 / 600 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hz : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab.le]
    exact fun hzero => ha0.not_ge hzero.1
  have hInt : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume a b :=
    intervalIntegral.intervalIntegrable_zpow (Or.inr hz)
  have hVal : (∫ t in a..b, t ^ (-2 : ℤ)) = a⁻¹ - b⁻¹ := by
    rw [integral_zpow (Or.inr ⟨by decide, hz⟩)]
    norm_num
    ring
  calc
    |∫ t in a..b, f t| ≤ ∫ t in a..b, |f t| :=
      intervalIntegral.abs_integral_le_integral_abs hab.le
    _ ≤ ∫ t in a..b, t ^ (-2 : ℤ) :=
      intervalIntegral.integral_mono_on hab.le hf.abs hInt h
    _ = a⁻¹ - b⁻¹ := hVal
    _ ≤ 1 / 600 := by
      have hInv : a⁻¹ ≤ (600 : ℝ)⁻¹ := inv_anti₀ (by norm_num) ha
      have hbInv : 0 ≤ b⁻¹ := inv_nonneg.mpr hb0.le
      simpa only [one_div] using (sub_le_self a⁻¹ hbInv).trans hInv

lemma sign_with_correction {t : ℝ} {i : ℕ} (ht₀ : 15000000 ≤ t) (ht₁ : t ≤ 15000040)
    (h : 1 / 20 < (-1 : ℝ) ^ (32672085 + i) *
      (2 * ∑ n ∈ Finset.Icc (1 : ℕ) 1545,
        cos (t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t) - t * log n) / √n)) :
    let a : ℝ := √(t / (2 * π))
    let p : ℝ := a - ⌊a⌋₊
    5 * t ^ (-(3 / 4 : ℝ)) < (-1 : ℝ) ^ (32672085 + i) *
      (2 * ∑ n ∈ Finset.Icc 1 ⌊a⌋₊,
        cos (t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t) - t * log n) / √n
        + (-1) ^ (⌊a⌋₊ + 1) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
          (cos (2 * π * (p ^ 2 - p - 1 / 16)) / cos (2 * π * p))) := by
  have ht : 0 < t := by linarith
  have hπ : 0 < 2 * π := by positivity
  let a := √(t / (2 * π))
  have ha₀ : 1545 ≤ a := by
    apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ hπ).2
    linarith [Real.pi_lt_d6]
  have ha₁ : a ≤ 15451 / 10 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by norm_num, (div_le_iff₀ hπ).2 ?_⟩
    linarith [Real.pi_gt_d6]
  have hfloor : ⌊a⌋₊ = 1545 := by
    apply (Nat.floor_eq_iff (Real.sqrt_nonneg _)).2
    exact ⟨by exact_mod_cast ha₀, by norm_num; linarith⟩
  let p := a - 1545
  have hp₀ : 0 ≤ p := sub_nonneg.mpr ha₀
  have hp₁ : p ≤ 1 / 10 := by dsimp [p]; linarith
  have hangle₀ : 0 ≤ 2 * π * p := mul_nonneg hπ.le hp₀
  have hangle₁ : 2 * π * p ≤ 2 / 3 := by
    calc
      2 * π * p ≤ 2 * π * (1 / 10) := mul_le_mul_of_nonneg_left hp₁ hπ.le
      _ ≤ 2 / 3 := by linarith [Real.pi_lt_d6]
  have hcos : (3 / 4 : ℝ) ≤ cos (2 * π * p) := by
    have hsq : (2 * π * p) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hangle₀ hangle₁ 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * p)]
  have hquot : |cos (2 * π * (p ^ 2 - p - 1 / 16)) / cos (2 * π * p)| ≤ 4 / 3 := by
    have hden : 0 < cos (2 * π * p) := by linarith
    rw [abs_div, abs_of_pos hden, div_le_iff₀ hden]
    linarith [Real.abs_cos_le_one (2 * π * (p ^ 2 - p - 1 / 16))]
  have hlength : (t / (2 * π)) ^ (-(1 / 4 : ℝ)) ≤ 1 / 39 := by
    apply OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.Lane.rpow_neg_quarter_le
      ht (by norm_num)
    linarith [Real.pi_lt_d6]
  have herror : t ^ (-(3 / 4 : ℝ)) ≤ 1 / 5000 := by
    apply OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.Lane.rpow_neg_three_quarters_le
      ht (by norm_num)
    have hcubed : (15000000 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht₀ 3
    linarith
  let correction :=
    (-1 : ℝ) ^ (1545 + 1 : ℕ) * (t / (2 * π)) ^ (-(1 / 4 : ℝ)) *
      (cos (2 * π * (p ^ 2 - p - 1 / 16)) / cos (2 * π * p))
  have hc : |(-1 : ℝ) ^ (32672085 + i) * correction| ≤ 4 / 117 := by
    have hlen₀ : 0 ≤ (t / (2 * π)) ^ (-(1 / 4 : ℝ)) := by positivity
    simp only [correction, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg hlen₀]
    linarith [mul_le_mul hlength hquot (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 39)]
  have hneg := (abs_le.mp hc).1
  dsimp only
  change ⌊√(t / (2 * π))⌋₊ = 1545 at hfloor
  rw [hfloor]
  push_cast
  change 5 * t ^ (-(3 / 4 : ℝ)) < (-1 : ℝ) ^ (32672085 + i) * (_ + correction)
  rw [mul_add]
  calc
    5 * t ^ (-(3 / 4 : ℝ)) ≤ 1 / 1000 := by linarith only [herror]
    _ < 1 / 20 - 4 / 117 := by norm_num
    _ < _ := by simpa only [sub_eq_add_neg] using add_lt_add_of_lt_of_le h hneg

theorem main : H1 → H2 → H3 → H4 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.H3 := by
  rintro ⟨phaseCount, hContinuous, hPointwise, hTuring⟩ hSigns hFirst hSecond
  unfold H2 at hSigns
  unfold H3 at hFirst
  unfold H4 at hSecond
  have hLow :=
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.prs_concat
      (s := 0) (n := 5064) (m := 5062) hFirst hSecond
  refine ⟨⟨?_, ?_⟩, hLow⟩
  · intro a b ha hab
    let smooth := fun t : ℝ => (t / 2 * log (t / (2 * π)) - t / 2 - π / 8 + 1 / (48 * t)) / π + 1
    let count := fun t : ℝ =>
      ∑' ρ : ℂ, if 0 < ρ.im ∧ ρ.im ≤ t then ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else (0 : ℝ)
    change |∫ t in a..b, count t - smooth t| ≤ _
    have hSubset : uIcc a b ⊆ Set.Ici (600 : ℝ) := by
      rw [uIcc_of_le hab.le]
      intro t ht
      exact ha.trans ht.1
    have hPhase : IntervalIntegrable phaseCount volume a b :=
      (hContinuous.mono hSubset).intervalIntegrable
    have hSmooth : IntervalIntegrable smooth volume a b := by
      apply (OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.smooth_continuousOn.mono
        ?_).intervalIntegrable
      intro t ht
      have ht600 : (600 : ℝ) ≤ t := hSubset ht
      exact (by norm_num : (0 : ℝ) < 600).trans_le ht600
    have hCount : IntervalIntegrable count volume a b :=
      OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2.count_mono.intervalIntegrable
    have hError := integrated_phase_error ha hab (hPhase.sub hSmooth)
      (fun t ht => hPointwise t (ha.trans ht.1))
    have hSplit : (∫ t in a..b, count t - smooth t) =
        (∫ t in a..b, count t - phaseCount t) + ∫ t in a..b, phaseCount t - smooth t := by
      rw [← intervalIntegral.integral_add (hCount.sub hPhase) (hPhase.sub hSmooth)]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [hSplit]
    have hlog : 0 ≤ log b := log_nonneg (by linarith)
    linarith [abs_add_le (∫ t in a..b, count t - phaseCount t)
      (∫ t in a..b, phaseCount t - smooth t), hTuring a b ha hab]
  · let offsets : List ℕ := [
      0, 3, 10, 19, 25, 32, 40, 49, 52, 58, 67, 75, 78, 85, 92, 98, 105, 110, 117, 122,
      137, 143, 148, 156, 166, 171, 175, 178, 188, 199, 202, 211, 217, 221, 232, 234, 242,
      250, 257, 265, 272, 273, 282, 287, 299, 308, 314, 321, 329, 333, 345, 347, 353, 357,
      367, 371, 380, 387, 392, 396, 410, 417, 420, 425, 435, 442, 450, 461, 464, 471, 474,
      480, 491, 498, 504, 515, 520, 523, 530, 535, 543, 550, 556, 561, 569, 584, 586]
    let τ : ℕ → ℚ := fun i => 15000000 + (offsets.getD i 0 : ℚ) / 16
    have hmono : ∀ i : Fin 86, τ i < τ ((i : ℕ) + 1) := by decide +kernel
    have hbounds : ∀ i : Fin 87, 15000000 ≤ τ i ∧ τ i ≤ 15000040 := by decide +kernel
    refine ⟨86, τ, fun i hi => hmono ⟨i, hi⟩, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · intro i hi
      have hI : i < 87 := by omega
      have hSign := hSigns ⟨i, hI⟩
      have hRange := hbounds ⟨i, hI⟩
      have hlo : (15000000 : ℝ) ≤ (τ i : ℝ) := by exact_mod_cast hRange.1
      have hhi : (τ i : ℝ) ≤ 15000040 := by exact_mod_cast hRange.2
      apply sign_with_correction hlo hhi
      dsimp only [τ]
      push_cast
      exact hSign
    · decide +kernel

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R3_H1_R2_H3_R1
