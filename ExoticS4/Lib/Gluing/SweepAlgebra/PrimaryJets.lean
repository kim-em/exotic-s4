module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Order.Preorder.Finite
public import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Simultaneous primary collision at arbitrary finite order

F l.2122–2158 tests the fixed-end comparisons after coalescing several primary colours
at once. A finite lower set of exponents specifies all coefficients retained in a jet.
Deleting a maximal monomial has kernel one copy of the common reduced fibre with its
natural polynomial action. This includes total-order jets and simultaneous rectangular
bounds on two groups of parameters.
-/

@[expose] public noncomputable section

namespace ExoticS4.SweepAlgebra.PrimaryJets

open MvPolynomial Set CategoryTheory

variable {σ R : Type*} [CommRing R]

/-- The monomial ideal killing exponents outside the retained region. -/
def discarded (R : Type*) [CommRing R] (s : Set (σ →₀ ℕ)) : Ideal (MvPolynomial σ R) :=
  Ideal.span ((fun d => monomial d (1 : R)) '' sᶜ)

/-- Membership in the truncating ideal is simultaneous vanishing of the retained
coefficients, over a coefficient ring which may have zero divisors (F l.2124–2138). -/
theorem mem_discarded {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) (p : MvPolynomial σ R) :
    p ∈ discarded R s ↔ ∀ d ∈ s, p.coeff d = 0 := by
  rw [discarded, mem_ideal_span_monomial_image]
  constructor
  · intro h d hd
    by_contra hn
    obtain ⟨e, he, hed⟩ := h d (mem_support_iff.mpr hn)
    exact he (hs hed hd)
  · intro h d hd
    exact ⟨d, fun hds => mem_support_iff.mp hd (h d hds), le_rfl⟩

private theorem lower_erase {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d}
    (hm : Maximal (· ∈ s) d) : IsLowerSet (s \ {d}) := by
  rintro a b hab ⟨hb, hbd⟩
  refine ⟨hs hab hb, ?_⟩
  rintro rfl
  exact hbd ((hm.2 hb hab).antisymm hab)

open Classical in
private theorem leading_product {s : Set (σ →₀ ℕ)} {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) (p : MvPolynomial σ R) {e : σ →₀ ℕ} (he : e ∈ s) :
    (p * monomial d 1).coeff e = if e = d then p.coeff 0 else 0 := by
  classical
  rw [coeff_mul_monomial']
  by_cases hd : d ≤ e
  · have h := le_antisymm (hm.2 he hd) hd
    simp [h]
  · have h : e ≠ d := fun heq => hd (heq ▸ le_rfl)
    simp [hd, h]

/-- The reduced coefficient ring, as a module over the polynomial ring of all increments. -/
abbrev Reduced (σ R : Type*) [CommRing R] :=
  MvPolynomial σ R ⧸ (idealOfVars σ R : Submodule _ _)

/-- Simultaneous finite-order neighbourhood as a polynomial module. -/
abbrev Jet (R : Type*) [CommRing R] (s : Set (σ →₀ ℕ)) :=
  MvPolynomial σ R ⧸ (discarded R s : Submodule _ _)

private theorem reduced_zero (p : MvPolynomial σ R) :
    p ∈ idealOfVars σ R ↔ p.coeff 0 = 0 := by
  rw [← ker_constantCoeff, RingHom.mem_ker, constantCoeff_eq]

/-- Multiplication by the last monomial inserts a copy of the reduced fibre. -/
def layerIn {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : Reduced σ R →ₗ[MvPolynomial σ R] Jet R s :=
  (idealOfVars σ R).mapQ (discarded R s) (LinearMap.mulRight _ (monomial d 1)) (by
    intro p hp
    apply (mem_discarded hs _).2
    intro e he
    change (p * monomial d 1).coeff e = 0
    simp [leading_product hm p he, (reduced_zero p).1 hp])

/-- Forget the newly retained monomial. -/
def layerOut {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : Jet R s →ₗ[MvPolynomial σ R] Jet R (s \ {d}) :=
  (discarded R s).mapQ (discarded R (s \ {d})) LinearMap.id (by
    intro p hp
    exact (mem_discarded (lower_erase hs hm) p).2 fun e he => (mem_discarded hs p).1 hp e he.1)

private theorem layerIn_injective {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : Function.Injective (layerIn (R := R) hs hm) := by
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨p⟩ hp
  apply (Submodule.Quotient.mk_eq_zero _).2
  apply (reduced_zero p).2
  have hp' : p * monomial d 1 ∈ discarded R s := (Submodule.Quotient.mk_eq_zero _).1 hp
  have hc := (mem_discarded hs _).1 hp' d hm.1
  simpa [leading_product hm p hm.1] using hc

/-- Exactness identifies the forgotten coefficient with the reduced layer. -/
theorem layer_exact {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : Function.Exact (layerIn (R := R) hs hm) (layerOut hs hm) := by
  classical
  rintro ⟨p⟩
  constructor
  · intro hp
    have hr := (mem_discarded (lower_erase hs hm) p).1 ((Submodule.Quotient.mk_eq_zero _).1 hp)
    refine ⟨Submodule.Quotient.mk (C (p.coeff d)), ?_⟩
    apply (Submodule.Quotient.eq _).2
    apply (mem_discarded hs _).2
    intro e he
    change ((C (p.coeff d) * monomial d 1) - p).coeff e = 0
    change (C (p.coeff d) * monomial d 1).coeff e - p.coeff e = 0
    rw [leading_product hm _ he]
    by_cases h : e = d
    · simp [h]
    · simp [h, hr e ⟨he, h⟩]
  · rintro ⟨⟨q⟩, hq⟩
    rw [← hq]
    apply (Submodule.Quotient.mk_eq_zero _).2
    exact (mem_discarded (lower_erase hs hm) _).2 fun e he => by
      change (q * monomial d 1).coeff e = 0
      simp [leading_product hm _ he.1, show e ≠ d from he.2]

/-- The actual short exact coefficient sequence for a single monomial layer,
with the polynomial action before coalescence (F l.2130–2141). -/
abbrev layer {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : ShortComplex (ModuleCat (MvPolynomial σ R)) :=
  ModuleCat.shortComplexOfCompEqZero (layerIn hs hm) (layerOut hs hm)
    (layer_exact hs hm).linearMap_comp_eq_zero

theorem layer_shortExact {s : Set (σ →₀ ℕ)} (hs : IsLowerSet s) {d : σ →₀ ℕ}
    (hm : Maximal (· ∈ s) d) : (layer (R := R) hs hm).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (layer_exact hs hm) (layerIn_injective hs hm) (by
    rintro ⟨p⟩
    exact ⟨Submodule.Quotient.mk p, rfl⟩)

open Limits Pretriangulated

universe u v

variable {ι S : Type u} [CommRing S] [HasDerivedCategory.{v} (ModuleCat.{u} (MvPolynomial ι S))]
  {D : Type*} [Category* D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : DerivedCategory (ModuleCat.{u} (MvPolynomial ι S)) ⥤ D}
  [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
  (η : F ⟶ G) [NatTrans.CommShift η ℤ]

/-- View a polynomial quotient as the argument of derived base change. -/
abbrev fibre (I : Ideal (MvPolynomial ι S)) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} (MvPolynomial ι S)) 0).obj
    (ModuleCat.of (MvPolynomial ι S) (MvPolynomial ι S ⧸ (I : Submodule _ _)))

private theorem extend_one {s : Set (ι →₀ ℕ)} (hs : IsLowerSet s) {d : ι →₀ ℕ}
    (hm : Maximal (· ∈ s) d) (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    (rest : IsIso (η.app (fibre (discarded S (s \ {d}))))) :
    IsIso (η.app (fibre (discarded S s))) := by
  let seq := layer_shortExact (R := S) hs hm
  let K := seq.singleTriangle
  let φ : F.mapTriangle.obj K ⟶ G.mapTriangle.obj K :=
    { hom₁ := η.app _
      hom₂ := η.app _
      hom₃ := η.app _
      comm₁ := η.naturality _
      comm₂ := η.naturality _
      comm₃ := by
        simp only [Functor.mapTriangle_obj, Triangle.mk_mor₃, Category.assoc,
          NatTrans.shift_app_comm, NatTrans.naturality_assoc] }
  exact isIso₂_of_isIso₁₃ φ (F.map_distinguished K seq.singleTriangle_distinguished)
    (G.map_distinguished K seq.singleTriangle_distinguished) zero rest

/-- A fixed-end exact comparison which is invertible on the common reduced fibre
is invertible on every finite lower set of increments. This applies to total
orders and independent orders on two groups of variables (F l.2122–2158). -/
theorem finite_jet_isIso (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    (s : Set (ι →₀ ℕ)) (hf : s.Finite) (hs : IsLowerSet s) :
    IsIso (η.app (fibre (discarded S s))) := by
  by_cases hn : s.Nonempty
  · obtain ⟨d, hm⟩ := hf.exists_maximal hn
    exact extend_one η hs hm zero (finite_jet_isIso zero _ hf.sdiff (lower_erase hs hm))
  · have hempty := not_nonempty_iff_eq_empty.mp hn
    subst s
    have htop : discarded S (∅ : Set (ι →₀ ℕ)) = ⊤ := by
      apply top_unique
      intro p _
      exact (mem_discarded isLowerSet_empty p).2 (by simp)
    have hz : IsZero (fibre (discarded S (∅ : Set (ι →₀ ℕ)))) :=
      (DerivedCategory.singleFunctor _ 0).map_isZero (ModuleCat.isZero_of_iff_subsingleton.mpr
        (Submodule.Quotient.subsingleton_iff.mpr htop))
    exact (F.map_isZero hz).isIso (G.map_isZero hz) _
termination_by s.ncard
decreasing_by
  exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr
    ⟨sdiff_subset, fun h => (show d ∉ s \ {d} by simp) (h.symm ▸ hm.1)⟩) hf

/-- Restrict coefficients on a retained region to a smaller lower set. -/
def restrictJet {s r : Set (σ →₀ ℕ)} (hs : IsLowerSet s) (hr : IsLowerSet r) (h : r ⊆ s) :
    Jet R s →ₗ[MvPolynomial σ R] Jet R r :=
  (discarded R s).mapQ (discarded R r) LinearMap.id (by
    intro p hp
    exact (mem_discarded hr p).2 fun d hd => (mem_discarded hs p).1 hp d (h hd))

/-- The recovered arrow can be restricted at any order. Recovering on the
smaller list first gives exactly the same restriction. In particular this
fixes the comparison of the projections in the inverse system (F l.2139–2155). -/
theorem recover_restrict (zero : IsIso (η.app (fibre (idealOfVars ι S))))
    {s r : Set (ι →₀ ℕ)} (hf : s.Finite) (hs : IsLowerSet s) (hr : IsLowerSet r) (h : r ⊆ s) :
    letI := finite_jet_isIso η zero s hf hs
    letI := finite_jet_isIso η zero r (hf.subset h) hr
    let res := (DerivedCategory.singleFunctor _ 0).map
      (ModuleCat.ofHom (restrictJet (R := S) hs hr h))
    G.map res ≫ inv (η.app (fibre (discarded S r))) =
      inv (η.app (fibre (discarded S s))) ≫ F.map res := by
  let := finite_jet_isIso η zero s hf hs
  let := finite_jet_isIso η zero r (hf.subset h) hr
  exact (IsIso.comp_inv_eq _).mpr (by simp [η.naturality])

/-- For the total-order truncations used in F l.2124–2145, the monomial ideal is
literally the power of the ideal of all primary increments. -/
theorem total_jet_isIso [Finite ι] (zero : IsIso (η.app (fibre (idealOfVars ι S)))) (n : ℕ) :
    IsIso (η.app (fibre (idealOfVars ι S ^ n))) := by
  let region := {d : ι →₀ ℕ | d.degree < n}
  have lower : IsLowerSet region := fun _ _ h hd => lt_of_le_of_lt (Finsupp.degree_mono h) hd
  have heq : discarded S region = idealOfVars ι S ^ n := by
    ext p
    exact (mem_discarded lower p).trans (mem_pow_idealOfVars_iff' n p).symm
  rw [← heq]
  exact finite_jet_isIso η zero region (Finsupp.finite_of_degree_lt n) lower

end ExoticS4.SweepAlgebra.PrimaryJets
