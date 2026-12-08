import OMAReductions.R_wp_abundance_conjecture_R1

/-!
Reduce low-dimensional abundance to the existence of rational pluricanonical sections in
dimensions 1, 2, and 3.

For a closed point, the geometric hypotheses ask for one positive power and a rational section
with nonnegative orders at height-one points and a unit representative at that closed point.
The Stacks Project, Tag 031T, supplies the algebraic argument for extending these rational
functions to chart sections. Their basic opens cover the scheme,
and projective compactness gives a single power by taking a common multiple on a finite subcover.

For the classical threefold input, see Keel, Matsuki and McKernan's log abundance theorem
with zero boundary and the correction to Chapter 6 (arXiv:math/0302360).
-/

open AlgebraicGeometry CategoryTheory Module Opposite Order TopologicalSpace
open OMA.S_wp_abundance_conjecture
open scoped AlgebraicGeometry BigOperators

namespace OMA.R_wp_abundance_conjecture_R1_H1_R1

private theorem projective_compact {K : Type} [Field K] {X : Scheme}
    {f : X ⟶ FieldSpec K} (hf : IsProjectiveOver f) : CompactSpace X := by
  obtain ⟨N, i, hi, _⟩ := hf
  let A := MvPolynomial (Fin (N + 1)) K
  let 𝒜 : ℕ → Submodule K A := projectiveGrading K N
  letI : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  have : IsScalarTower K (𝒜 0) A :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := (𝒜 0)) (A := A) fun _ => rfl
  have : Algebra.FiniteType (𝒜 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType K (𝒜 0) A
  let j : X ⟶ Proj 𝒜 := i
  have : IsClosedImmersion j := hi
  exact QuasiCompact.compactSpace_of_compactSpace (j ≫ Proj.toSpecZero 𝒜)

private theorem exists_closed_specialization {X : Scheme} [CompactSpace X] (x : X) :
    ∃ y : X, IsClosed ({y} : Set X) ∧ x ⤳ y := by
  obtain ⟨S, hSsub, ⟨y, hy⟩, hSclosed, hmin⟩ :=
    isClosed_closure.exists_minimal_nonempty_closed_subset
      (Set.singleton_nonempty x).closure
  have hyCl : closure ({y} : Set X) = S :=
    hmin _ (closure_minimal (Set.singleton_subset_iff.mpr hy) hSclosed)
      (Set.singleton_nonempty y).closure isClosed_closure
  have hySingleton : closure ({y} : Set X) = {y} := by
    apply Set.Subset.antisymm ?_ subset_closure
    intro z hz
    have hzCl : closure ({z} : Set X) = S :=
      hmin _ (closure_minimal (Set.singleton_subset_iff.mpr (hyCl ▸ hz)) hSclosed)
        (Set.singleton_nonempty z).closure isClosed_closure
    have hyz : y ⤳ z := specializes_iff_mem_closure.mpr hz
    have hzy : z ⤳ y := specializes_iff_mem_closure.mpr (hzCl.symm ▸ hy)
    exact Set.mem_singleton_iff.mpr (hzy.antisymm hyz).eq
  exact ⟨y, hySingleton ▸ isClosed_closure, specializes_iff_mem_closure.mpr (hSsub hy)⟩

private theorem semiample_of_closed_point_sections {X : Scheme} [IsIntegral X] [CompactSpace X]
    (L : CartierData X)
    (h : ∀ x : X, IsClosed ({x} : Set X) →
      ∃ (n : ℕ) (_ : 0 < n) (s : X.functionField) (a : ∀ i, Γ(X, L.U i)),
        (∀ i, letI := L.nonempty i
          X.germToFunctionField (L.U i) (a i) = s * (L.equation i).val ^ n) ∧
        ∃ (i : Fin L.size) (hi : x ∈ L.U i),
          IsUnit (X.presheaf.germ (L.U i) x hi (a i))) : IsSemiample L := by
  classical
  let Z := {x : X // IsClosed ({x} : Set X)}
  choose n hn s a ha i hi hunit using fun x : Z => h x.1 x.2
  let U (x : Z) : X.Opens := X.basicOpen (a x (i x))
  have hU (x : Z) : x.1 ∈ U x :=
    (X.mem_basicOpen (a x (i x)) x.1 (hi x)).2 (hunit x)
  have hcover : (Set.univ : Set X) ⊆ ⋃ x : Z, (U x : Set X) := by
    intro x _
    obtain ⟨y, hy, hxy⟩ := exists_closed_specialization x
    let z : Z := ⟨y, hy⟩
    exact Set.mem_iUnion.mpr ⟨z, hxy.mem_open (U z).isOpen (hU z)⟩
  obtain ⟨t, ht⟩ :=
    isCompact_univ.elim_finite_subcover (fun x : Z => (U x : Set X))
      (fun x => (U x).isOpen) hcover
  let N := ∏ x ∈ t, n x
  refine ⟨N, Finset.prod_pos (fun x _ => hn x), fun x => ?_⟩
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨hyt, hxy⟩ := Set.mem_iUnion.mp hy
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hyt
  obtain ⟨hx, hxunit⟩ := (X.mem_basicOpen'' (a y (i y)) x).mp hxy
  refine ⟨s y ^ k, fun j => a y j ^ k, ?_, ⟨i y, hx, ?_⟩⟩
  · intro j
    have := L.nonempty j
    rw [map_pow, ha y j, mul_pow, ← pow_mul, ← hk]
  · rw [map_pow]
    exact hxunit.pow k

/-- A normal Noetherian domain is the intersection of its codimension-one localizations. -/
private theorem mem_ring_of_height_one {R K : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
    (x : K) (hx : ∀ p : PrimeSpectrum R, p.asIdeal.height = 1 →
      ∃ a b : R, b ∉ p.asIdeal ∧ x * algebraMap R K b = algebraMap R K a) :
    ∃ a : R, algebraMap R K a = x := by
  classical
  let A := (Algebra.linearMap R K).range
  let xq : K ⧸ A := A.mkQ x
  by_contra! hnot
  have hxq : xq ≠ 0 := by
    intro he
    obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero A).mp he
    exact hnot a ha
  obtain ⟨p, hp, hpx⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R _ hxq
  have hpPrime : p.IsPrime := hp.isPrime
  obtain ⟨_, wq, hwq⟩ := isAssociatedPrime_iff.mp hp
  obtain ⟨w, rfl⟩ := A.mkQ_surjective wq
  have hdenom (b : R) : b ∈ p ↔ ∃ a : R, w * algebraMap R K b = algebraMap R K a := by
    rw [hwq, Submodule.mem_colon_singleton, Submodule.mem_bot, ← map_smul,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    rw [Algebra.smul_def]
    change (∃ a : R, algebraMap R K a = algebraMap R K b * w) ↔ _
    rw [mul_comm (algebraMap R K b) w]
    exact exists_congr fun a => eq_comm
  have hw : ¬ ∃ a : R, algebraMap R K a = w := by
    rintro ⟨a, rfl⟩
    exact hpPrime.ne_top ((Ideal.eq_top_iff_one p).mpr ((hdenom 1).mpr ⟨a, by simp⟩))
  have hpne : p ≠ ⊥ := by
    obtain ⟨a, b, hb, hwab⟩ := IsFractionRing.div_surjective (A := R) w
    have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hbK : algebraMap R K b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hb0
    have hpB : b ∈ p := (hdenom b).mpr ⟨a, ((div_eq_iff hbK).mp hwab).symm⟩
    exact fun h => hb0 (by simpa [h] using hpB)
  obtain ⟨b, hb, c, hc, hbc⟩ : ∃ b ∈ p, ∃ c ∉ p,
      w * algebraMap R K b = algebraMap R K c := by
    by_contra! h
    obtain ⟨r, hr, hr0⟩ := (Submodule.ne_bot_iff p).mp hpne
    let P := Submodule.map (Algebra.linearMap R K) p
    have hP : P ≠ ⊥ := (Submodule.ne_bot_iff P).mpr
      ⟨algebraMap R K r, ⟨r, hr, rfl⟩, (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hr0⟩
    have hInt : IsIntegral R w := by
      apply isIntegral_of_smul_mem_submodule P hP ((IsNoetherian.noetherian p).map _) w
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨d, hd⟩ := (hdenom a).mp ha
      have hdp : d ∈ p := not_not.mp fun hn => h a ha d hn hd
      exact ⟨d, hdp, by simpa [Algebra.smul_def] using hd.symm⟩
    exact hw (IsIntegrallyClosed.isIntegral_iff.mp hInt)
  let Rp := Localization.AtPrime p
  have ht : IsLocalRing.maximalIdeal Rp = Ideal.span {algebraMap R Rp b} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      obtain ⟨d, hd⟩ := (hdenom r).mp hr
      have hrb : r * c = b * d := IsFractionRing.injective R K (by
        rw [map_mul, map_mul, ← hbc, ← hd]
        ring)
      obtain ⟨u, hu⟩ := IsLocalization.map_units Rp (⟨c, hc⟩ : p.primeCompl)
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      refine ⟨algebraMap R Rp d * (↑u⁻¹ : Rp), ?_⟩
      rw [← mul_assoc]
      apply (Units.eq_mul_inv_iff_mul_eq u).mpr
      rw [hu, ← map_mul, ← map_mul, hrb]
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hb))
  have : (IsLocalRing.maximalIdeal Rp).IsPrincipal := ⟨_, ht⟩
  have hpl : p.height ≤ 1 := by
    have h := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes_of_isLocalRing
      (IsLocalRing.maximalIdeal Rp) (by rw [Ideal.minimalPrimes_eq_subsingleton_self]; rfl)
    rwa [← IsLocalization.height_under p.primeCompl (IsLocalRing.maximalIdeal Rp),
      Localization.AtPrime.under_maximalIdeal] at h
  have hp1 : p.height = 1 := le_antisymm hpl
    (Order.one_le_iff_ne_zero.mpr (fun h => hpne (Ideal.height_eq_zero_iff_eq_bot.mp h)))
  obtain ⟨a, b, hb, hxe⟩ := hx ⟨p, hpPrime⟩ hp1
  apply hb (hpx ?_)
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change b • A.mkQ x = 0
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨a, by simpa [Algebra.smul_def, mul_comm] using hxe.symm⟩

private theorem local_integer_of_ord_nonneg {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X] {x : X} (hnormal : IsIntegrallyClosed (X.presheaf.stalk x))
    (hx : coheight x = 1) {r : X.functionField} (hr : r ≠ 0) (hord : 0 ≤ Scheme.ord r x) :
    ∃ a : X.presheaf.stalk x, algebraMap (X.presheaf.stalk x) X.functionField a = r := by
  let R := X.presheaf.stalk x
  have hdim : ringKrullDim R = 1 := by
    rw [show ringKrullDim R = _ from ringKrullDim_stalk_eq_coheight x, hx]
    rfl
  have hdim1 : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hx.le
  have hdimLE : Ring.DimensionLEOne R :=
    ⟨fun {p} hp hp' => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim1 p hp hp'⟩
  have hnotField : ¬ IsField R := fun hf =>
    zero_ne_one ((ringKrullDim_eq_zero_of_isField hf).symm.trans hdim)
  have hdedekind : IsDedekindDomain R :=
    (isDedekindDomain_iff R X.functionField).mpr
      ⟨inferInstance, inferInstance, hdimLE, (isIntegrallyClosed_iff _).mp hnormal⟩
  have : IsDiscreteValuationRing R := ((IsDiscreteValuationRing.TFAE R hnotField).out 2 0).mp hdedekind
  have hval : 1 ≤ Ring.ordFrac R r := by
    exact (Scheme.le_ord_iff hx hr).mp hord
  rw [Ring.ordFrac_eq_valuation_inv] at hval
  exact IsDiscreteValuationRing.exists_lift_of_le_one (one_le_inv_iff₀.mp hval).2

private theorem point_over_affine_prime {X : Scheme} {V : X.Opens} (hV : IsAffineOpen V)
    (p : PrimeSpectrum Γ(X, V)) : ∃ y : V, hV.primeIdealOf y = p := by
  let p' : ↥(Spec Γ(X, V)) := p
  have hround : hV.isoSpec.hom.base (hV.isoSpec.inv.base p') = p := by
    rw [← Scheme.Hom.comp_apply, hV.isoSpec.inv_hom_id]
    rfl
  exact ⟨hV.isoSpec.inv.base p', hround⟩

private theorem section_of_affine_orders {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    {V : X.Opens} (hV : IsAffineOpen V) [Nonempty V]
    {r : X.functionField} (hr : r ≠ 0)
    (hord : ∀ y : X, y ∈ V → coheight y = 1 → 0 ≤ Scheme.ord r y) :
    ∃ a : Γ(X, V), X.germToFunctionField V a = r := by
  let R := Γ(X, V)
  have : IsDomain R := IsIntegral.component_integral V
  have : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsFractionRing R X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X V hV
  have : IsIntegrallyClosed R := by
    apply IsIntegrallyClosed.of_localization_maximal
    intro p _ hp
    have : p.IsPrime := hp.isPrime
    obtain ⟨y, hy⟩ := point_over_affine_prime hV (⟨p, hp.isPrime⟩ : PrimeSpectrum R)
    have : IsLocalization.AtPrime (X.presheaf.stalk y.1) p := by
      have h := hV.isLocalization_stalk y
      rwa [hy] at h
    have := hnormal y.1
    exact IsIntegrallyClosed.of_equiv
      (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk y.1) (Localization.AtPrime p)).toRingEquiv
  refine mem_ring_of_height_one r fun p hp => ?_
  obtain ⟨y, hy⟩ := point_over_affine_prime hV p
  have hcodim : coheight (y : X) = 1 := by
    rw [show (y : X) = V.ι y from rfl,
      coheight_eq_of_isOpenImmersion V.ι (x := y),
      ← coheight_eq_of_isOpenImmersion hV.isoSpec.hom (x := y),
      ← idealHeight_eq_coheight, show hV.isoSpec.hom y = p from hy]
    exact hp
  obtain ⟨a, ha⟩ := local_integer_of_ord_nonneg (hnormal y.1) hcodim hr (hord y.1 y.2 hcodim)
  have : IsLocalization.AtPrime (X.presheaf.stalk y.1) p.asIdeal := by
    have h := hV.isLocalization_stalk y
    rwa [hy] at h
  obtain ⟨⟨b, s⟩, hab⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl a
  change IsLocalization.mk' (X.presheaf.stalk y.1) b s = a at hab
  have hlocal := IsLocalization.mk'_spec (X.presheaf.stalk y.1) b s
  rw [hab] at hlocal
  have hfield := congrArg (algebraMap (X.presheaf.stalk y.1) X.functionField) hlocal
  rw [map_mul, ha] at hfield
  have := functionField_isScalarTower X V y
  exact ⟨b, s.val, s.prop, by simpa only [← IsScalarTower.algebraMap_apply] using hfield⟩

private theorem germ_of_restrict {X : Scheme} [IsIntegral X] {U V : X.Opens}
    [Nonempty U] [Nonempty V] (f : V ⟶ U) (a : Γ(X, U)) :
    X.germToFunctionField V (X.presheaf.map f.op a) = X.germToFunctionField U a :=
  X.presheaf.germ_res_apply f _ _ a

/-- A nonzero rational function with no height-one poles on an open is a section there. -/
private theorem section_of_nonneg_orders (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X]
    (hnormal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (U : X.Opens) [Nonempty U] (r : X.functionField) (hr : r ≠ 0)
    (hord : ∀ y : X, y ∈ U → coheight y = 1 → 0 ≤ Scheme.ord r y) :
    ∃ a : Γ(X, U), X.germToFunctionField U a = r := by
  classical
  have hcover (x : U) : ∃ V : X.Opens, IsAffineOpen V ∧ x.1 ∈ V ∧ V ≤ U := by
    obtain ⟨_, ⟨V, hV, rfl⟩, hx, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open x.2 U.isOpen
    exact ⟨V, hV, hx, hVU⟩
  choose V hV hx hVU using hcover
  have hVne (x : U) : Nonempty (V x) := ⟨⟨x.1, hx x⟩⟩
  have hsec (x : U) : ∃ a : Γ(X, V x), X.germToFunctionField (V x) a = r :=
    section_of_affine_orders hnormal (hV x) hr (fun y hy hcy => hord y (hVU x hy) hcy)
  choose a ha using hsec
  let inc (i : U) : V i ⟶ U := homOfLE (hVU i)
  have hle : U ≤ ⨆ i : U, V i := fun x hxU => Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hx ⟨x, hxU⟩⟩
  have hcompatible : TopCat.Presheaf.IsCompatible X.presheaf V a := by
    intro i j
    have hgen (k : U) : genericPoint X ∈ V k :=
      ((genericPoint_spec X).mem_open_set_iff (V k).isOpen).mpr (by simpa using hVne k)
    have hg : genericPoint X ∈ (V i ⊓ V j : X.Opens) := ⟨hgen i, hgen j⟩
    apply germ_injective_of_isIntegral X (genericPoint X) hg
    rw [X.presheaf.germ_res_apply, X.presheaf.germ_res_apply]
    exact (ha i).trans (ha j).symm
  obtain ⟨s, hs, -⟩ := X.toLocallyRingedSpace.toRingedSpace.sheaf.existsUnique_gluing'
    V U inc hle a hcompatible
  obtain ⟨x⟩ := ‹Nonempty U›
  have : Nonempty (V x) := hVne x
  let sectionOnU : Γ(X, U) := s
  have hres : X.presheaf.map (inc x).op sectionOnU = a x := hs x
  refine ⟨sectionOnU, (germ_of_restrict (inc x) sectionOnU).symm.trans ?_⟩
  rw [hres, ha x]

/-- Pointwise effective pluricanonical sections for curves. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    topologicalKrullDim X = ((1 : ℕ) : WithBot ℕ∞) →
    ∀ v : Fin 1 → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L → IsNef f L →
      ∀ x : X, IsClosed ({x} : Set X) →
        ∃ (n : ℕ) (_ : 0 < n) (s : X.functionField), s ≠ 0 ∧
          (∀ (i : Fin L.size) (y : X), y ∈ L.U i → coheight y = 1 →
            0 ≤ Scheme.ord (s * (L.equation i).val ^ n) y) ∧
          ∃ (i : Fin L.size) (_ : x ∈ L.U i) (u : (X.presheaf.stalk x)ˣ),
            algebraMap (X.presheaf.stalk x) X.functionField u.val =
              s * (L.equation i).val ^ n

/-- Pointwise effective pluricanonical sections for surfaces. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞) →
    ∀ v : Fin 2 → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L → IsNef f L →
      ∀ x : X, IsClosed ({x} : Set X) →
        ∃ (n : ℕ) (_ : 0 < n) (s : X.functionField), s ≠ 0 ∧
          (∀ (i : Fin L.size) (y : X), y ∈ L.U i → coheight y = 1 →
            0 ≤ Scheme.ord (s * (L.equation i).val ^ n) y) ∧
          ∃ (i : Fin L.size) (_ : x ∈ L.U i) (u : (X.presheaf.stalk x)ˣ),
            algebraMap (X.presheaf.stalk x) X.functionField u.val =
              s * (L.equation i).val ^ n

/-- Pointwise effective pluricanonical sections for threefolds. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
    IsProjectiveOver f →
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
    topologicalKrullDim X = ((3 : ℕ) : WithBot ℕ∞) →
    ∀ v : Fin 3 → X.functionField, rationalForm f v ≠ 0 →
    ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
      2 ≤ L.size → (∀ i : Fin L.size, L.U i ≠ ⊤) →
      IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L → IsNef f L →
      ∀ x : X, IsClosed ({x} : Set X) →
        ∃ (n : ℕ) (_ : 0 < n) (s : X.functionField), s ≠ 0 ∧
          (∀ (i : Fin L.size) (y : X), y ∈ L.U i → coheight y = 1 →
            0 ≤ Scheme.ord (s * (L.equation i).val ^ n) y) ∧
          ∃ (i : Fin L.size) (_ : x ∈ L.U i) (u : (X.presheaf.stalk x)ˣ),
            algebraMap (X.presheaf.stalk x) X.functionField u.val =
              s * (L.equation i).val ^ n

theorem main : H1 → H2 → H3 → OMA.R_wp_abundance_conjecture_R1.H1 := by
  intro hcurve hsurface hthree K _ _ _ X _ _ f hproj hnorm d hd₁ hd₃ hdim
    v hv m hm L hsize hchart hcan hklt hnef
  have : CompactSpace X := projective_compact hproj
  apply semiample_of_closed_point_sections L
  intro x hx
  have hsection :
      ∃ (n : ℕ) (_ : 0 < n) (s : X.functionField), s ≠ 0 ∧
        (∀ (i : Fin L.size) (y : X), y ∈ L.U i → coheight y = 1 →
          0 ≤ Scheme.ord (s * (L.equation i).val ^ n) y) ∧
        ∃ (i : Fin L.size) (_ : x ∈ L.U i) (u : (X.presheaf.stalk x)ˣ),
          algebraMap (X.presheaf.stalk x) X.functionField u.val =
            s * (L.equation i).val ^ n := by
    interval_cases d
    · exact hcurve K X f hproj hnorm hdim v hv m hm L hsize hchart hcan hklt hnef x hx
    · exact hsurface K X f hproj hnorm hdim v hv m hm L hsize hchart hcan hklt hnef x hx
    · exact hthree K X f hproj hnorm hdim v hv m hm L hsize hchart hcan hklt hnef x hx
  obtain ⟨n, hn, s, hs, hord, i, hxi, u, hu⟩ := hsection
  have hlocal (j : Fin L.size) :
      ∃ a : Γ(X, L.U j), letI := L.nonempty j
        X.germToFunctionField (L.U j) a = s * (L.equation j).val ^ n := by
    have := L.nonempty j
    exact section_of_nonneg_orders X hnorm (L.U j) _
      (mul_ne_zero hs (pow_ne_zero _ (L.equation j).ne_zero)) (hord j)
  choose a ha using hlocal
  refine ⟨n, hn, s, a, ha, i, hxi, ?_⟩
  have := L.nonempty i
  have hvalue : X.presheaf.germ (L.U i) x hxi (a i) = u.val := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    rw [X.algebraMap_germ_eq_germToFunctionField hxi, ha i, hu]
  rw [hvalue]
  exact u.isUnit

end OMA.R_wp_abundance_conjecture_R1_H1_R1
