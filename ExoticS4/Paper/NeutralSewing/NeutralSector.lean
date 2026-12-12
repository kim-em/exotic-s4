module

public import ExoticS4.Lib.Homological.DGCat.CohomologyBar
public import ExoticS4.Paper.NeutralSewing.Projection

/-!
# The neutral sewing as the sign invariants of the charge-zero sector

The neutral chain model of a rooted sewing is cut out of the full rooted direct
sum by the total quotient charge projection and the root sign changes
(X l.3016–3027, 3046–3070). Since every sign change fixes the total charge
zero, it restricts to the charge-zero summand. Here we prove that the neutral
model is the common fixed subcomplex of these restricted sign changes: the
inclusion of the zero summand and the projection onto it are mutually inverse
bigraded chain isomorphisms. This is the identification
`We ≃ (Wgraded 0)ˢⁱᵍⁿ` of [U09](blueprint/spikes/U09.md), item 3, on the
supplied graded model `RootedModel`.

The general statement concerns any direct sum `⨁ γ, A γ` and any family of
chain maps carrying the zero summand into itself
(`zeroSectorInvariants_toNeutral_bijective`). The comparison of the graded
model with the actual rooted bar is a separate geometric input.
-/

@[expose] public section

noncomputable section

namespace ExoticS4.NeutralSewing

open GComplex

variable {k : Type} [CommRing k]

section General

variable {Γ : Type} [Zero Γ] (A : Γ → GComplex k) {ι : Type}
  (σ : ι → Hom (sum Γ A) (sum Γ A))
  (hσ : ∀ s (x : (A 0).V), ∃ y, (σ s).f (sumIncl A 0 x) = sumIncl A 0 y)

omit [Zero Γ] in
theorem sumProjHom_sumIncl (i : Γ) (x : (A i).V) :
    (sumProjHom A i).f (sumIncl A i x) = x := by
  classical
  exact DirectSum.component.lof_self k (M := fun i => (A i).V) i x

/-- On a direct sum, the zero-component projector factors through the zero
summand. -/
theorem zeroProject_eq_sumIncl (x : (sum Γ A).V) :
    (zeroProject A).f x = sumIncl A 0 ((sumProjHom A 0).f x) := by
  classical
  refine LinearMap.congr_fun (f := (zeroProject A).f)
    (g := sumIncl A 0 ∘ₗ (sumProjHom A 0).f) (sum_ext fun γ y => ?_) x
  rw [zeroProject_apply_sumIncl, LinearMap.comp_apply]
  by_cases h : γ = 0
  · subst h
    rw [ite_eq_left_of_eq_true _ _ (eq_self _), sumProjHom_sumIncl]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    have hp : (sumProjHom A 0).f (sumIncl A γ y) = 0 :=
      (DirectSum.component.of k (M := fun i => (A i).V) 0 γ y).trans (dite_eq_right h)
    rw [hp, map_zero]

/-- A chain map of the direct sum restricted to the zero summand. -/
def zeroSign (s : ι) : Hom (A 0) (A 0) :=
  (sumProjHom A 0).comp ((σ s).comp (sumInclHom A 0))

theorem zeroSign_apply (s : ι) (x : (A 0).V) :
    (zeroSign A σ s).f x = (sumProjHom A 0).f ((σ s).f (sumIncl A 0 x)) := rfl

include hσ in
theorem sumIncl_zeroSign (s : ι) (x : (A 0).V) :
    sumIncl A 0 ((zeroSign A σ s).f x) = (σ s).f (sumIncl A 0 x) := by
  obtain ⟨y, hy⟩ := hσ s x
  rw [zeroSign_apply, hy, sumProjHom_sumIncl]

/-- The common fixed subcomplex of the zero projector and the family `σ`. -/
def neutralFixed : Subcomplex (sum Γ A) :=
  fixedSubcomplex fun s : Option ι => s.elim (zeroProject A) σ

/-- The common invariants of the restricted family on the zero summand. -/
def zeroSectorInvariants : Subcomplex (A 0) := fixedSubcomplex (zeroSign A σ)

theorem mem_neutralFixed_iff (x : (sum Γ A).V) :
    x ∈ (neutralFixed A σ).carrier ↔
      (zeroProject A).f x = x ∧ ∀ s, (σ s).f x = x := by
  refine ⟨fun hx => ⟨(Submodule.mem_iInf _).mp hx none,
    fun s => (Submodule.mem_iInf _).mp hx (some s)⟩, fun ⟨h0, hs⟩ =>
      (Submodule.mem_iInf _).mpr fun o => ?_⟩
  cases o with
  | none => exact h0
  | some s => exact hs s

theorem mem_zeroSectorInvariants_iff (x : (A 0).V) :
    x ∈ (zeroSectorInvariants A σ).carrier ↔ ∀ s, (zeroSign A σ s).f x = x :=
  Submodule.mem_iInf _

/-- The zero summand inclusion, from the restricted invariants to the neutral
subcomplex. -/
def toNeutral : Hom (zeroSectorInvariants A σ).complex (neutralFixed A σ).complex where
  f := (sumIncl A 0 ∘ₗ (zeroSectorInvariants A σ).carrier.subtype).codRestrict
    (neutralFixed A σ).carrier fun x => by
      classical
      have hx := (mem_zeroSectorInvariants_iff A σ x.val).mp x.property
      refine (mem_neutralFixed_iff A σ _).mpr ⟨?_, fun s => ?_⟩
      · change (zeroProject A).f (sumIncl A 0 x.val) = sumIncl A 0 x.val
        rw [zeroProject_apply_sumIncl, ite_eq_left_of_eq_true _ _ (eq_self _)]
      · change (σ s).f (sumIncl A 0 x.val) = sumIncl A 0 x.val
        rw [← sumIncl_zeroSign A σ hσ, hx s]
  comm := LinearMap.ext fun x => Subtype.ext (sum_d_incl A 0 x.val).symm
  deg_le _ _ _ hx := sumIncl_mem A 0 hx

theorem toNeutral_apply (x : (zeroSectorInvariants A σ).complex.V) :
    ((toNeutral A σ hσ).f x).val = sumIncl A 0 x.val := rfl

/-- The projection onto the zero summand, from the neutral subcomplex to the
restricted invariants. -/
def fromNeutral : Hom (neutralFixed A σ).complex (zeroSectorInvariants A σ).complex where
  f := ((sumProjHom A 0).f ∘ₗ (neutralFixed A σ).carrier.subtype).codRestrict
    (zeroSectorInvariants A σ).carrier fun z => by
      obtain ⟨h0, hs⟩ := (mem_neutralFixed_iff A σ z.val).mp z.property
      refine (mem_zeroSectorInvariants_iff A σ _).mpr fun s => ?_
      change (zeroSign A σ s).f ((sumProjHom A 0).f z.val) = (sumProjHom A 0).f z.val
      rw [zeroSign_apply, ← zeroProject_eq_sumIncl, h0, hs s]
  comm := LinearMap.ext fun z => Subtype.ext ((sumProjHom A 0).comm_apply z.val)
  deg_le h q _ hx := (sumProjHom A 0).deg_le h q hx

theorem fromNeutral_apply (z : (neutralFixed A σ).complex.V) :
    ((fromNeutral A σ).f z).val = (sumProjHom A 0).f z.val := rfl

theorem fromNeutral_toNeutral (x : (zeroSectorInvariants A σ).complex.V) :
    (fromNeutral A σ).f ((toNeutral A σ hσ).f x) = x :=
  Subtype.ext (sumProjHom_sumIncl A 0 x.val)

theorem toNeutral_fromNeutral (z : (neutralFixed A σ).complex.V) :
    (toNeutral A σ hσ).f ((fromNeutral A σ).f z) = z := by
  obtain ⟨h0, -⟩ := (mem_neutralFixed_iff A σ z.val).mp z.property
  exact Subtype.ext ((zeroProject_eq_sumIncl A z.val).symm.trans h0)

/-- **The neutral part is the invariants of the zero sector** (X l.3016–3070).
The zero summand inclusion is a bigraded chain isomorphism. -/
theorem zeroSectorInvariants_toNeutral_bijective :
    Function.Bijective (toNeutral A σ hσ).f :=
  ⟨Function.LeftInverse.injective (fromNeutral_toNeutral A σ hσ),
    Function.RightInverse.surjective (toNeutral_fromNeutral A σ hσ)⟩

include hσ in
theorem fromNeutral_bijective : Function.Bijective (fromNeutral A σ).f :=
  ⟨Function.LeftInverse.injective (toNeutral_fromNeutral A σ hσ),
    Function.RightInverse.surjective (fromNeutral_toNeutral A σ hσ)⟩

theorem toNeutral_quasiIso : (toNeutral A σ hσ).QuasiIso :=
  Hom.quasiIso_of_bijective _ (zeroSectorInvariants_toNeutral_bijective A σ hσ)

include hσ in
theorem fromNeutral_quasiIso : (fromNeutral A σ).QuasiIso :=
  Hom.quasiIso_of_bijective _ (fromNeutral_bijective A σ hσ)

end General

namespace RootedModel

variable (M : RootedModel k)

/-- Every root change carries the charge-zero sector into itself
(X l.2791–2792, 3068–3070). -/
theorem sign_zeroSector (s : M.PageCut ⊕ Fin 4) (x : (M.sector 0).V) :
    ∃ y, (M.sign s).f (sumIncl M.sector 0 x) = sumIncl M.sector 0 y := by
  obtain ⟨y, hy⟩ := M.sign_sector s 0 x
  exact (fun (γ : M.Charge) (hγ : γ = 0) (y : (M.sector γ).V)
      (hy : (M.sign s).f (sumIncl M.sector 0 x) = sumIncl M.sector γ y) => by
    subst hγ
    exact ⟨y, hy⟩) _ (map_zero (M.signCharge s)) y hy

/-- The root change restricted to the charge-zero sector (X l.3068–3070). -/
abbrev zeroSign (s : M.PageCut ⊕ Fin 4) : Hom (M.sector 0) (M.sector 0) :=
  NeutralSewing.zeroSign M.sector M.sign s

theorem sumIncl_zeroSign (s : M.PageCut ⊕ Fin 4) (x : (M.sector 0).V) :
    sumIncl M.sector 0 ((M.zeroSign s).f x) = (M.sign s).f (sumIncl M.sector 0 x) :=
  NeutralSewing.sumIncl_zeroSign M.sector M.sign M.sign_zeroSector s x

/-- The restricted root changes are involutions. -/
theorem zeroSign_involution (s : M.PageCut ⊕ Fin 4) (x : (M.sector 0).V) :
    (M.zeroSign s).f ((M.zeroSign s).f x) = x := by
  rw [NeutralSewing.zeroSign_apply, sumIncl_zeroSign, M.sign_involution,
    sumProjHom_sumIncl]

/-- The restricted root changes commute. -/
theorem zeroSign_commute (s t : M.PageCut ⊕ Fin 4) (x : (M.sector 0).V) :
    (M.zeroSign s).f ((M.zeroSign t).f x) = (M.zeroSign t).f ((M.zeroSign s).f x) := by
  rw [NeutralSewing.zeroSign_apply, sumIncl_zeroSign, M.sign_commute,
    ← sumIncl_zeroSign, ← NeutralSewing.zeroSign_apply]

/-- The sign invariants of the charge-zero sector, `(Wgraded 0)ˢⁱᵍⁿ`
(X l.3046–3070). -/
abbrev zeroSectorInvariants : Subcomplex (M.sector 0) :=
  NeutralSewing.zeroSectorInvariants M.sector M.sign

/-- The inclusion of the sign invariants of the zero sector into the neutral
chain model (X l.3024–3027, 3070). -/
def sectorToNeutral : Hom M.zeroSectorInvariants.complex M.neutral :=
  toNeutral M.sector M.sign M.sign_zeroSector

/-- The projection of the neutral chain model to the zero sector. -/
def neutralToSector : Hom M.neutral M.zeroSectorInvariants.complex :=
  fromNeutral M.sector M.sign

theorem sectorToNeutral_apply (x : M.zeroSectorInvariants.complex.V) :
    (M.sectorToNeutral.f x).val = sumIncl M.sector 0 x.val := rfl

theorem neutralToSector_sectorToNeutral (x : M.zeroSectorInvariants.complex.V) :
    M.neutralToSector.f (M.sectorToNeutral.f x) = x :=
  fromNeutral_toNeutral M.sector M.sign M.sign_zeroSector x

theorem sectorToNeutral_neutralToSector (z : M.neutral.V) :
    M.sectorToNeutral.f (M.neutralToSector.f z) = z :=
  toNeutral_fromNeutral M.sector M.sign M.sign_zeroSector z

/-- **`We ≃ (Wgraded 0)ˢⁱᵍⁿ`** (X l.3016–3070; U09 item 3). The neutral chain
model is isomorphic, by the zero summand inclusion, to the common invariants of
the root changes on the charge-zero sector. -/
theorem sectorToNeutral_bijective : Function.Bijective M.sectorToNeutral.f :=
  zeroSectorInvariants_toNeutral_bijective M.sector M.sign M.sign_zeroSector

theorem neutralToSector_bijective : Function.Bijective M.neutralToSector.f :=
  fromNeutral_bijective M.sector M.sign M.sign_zeroSector

theorem sectorToNeutral_quasiIso : M.sectorToNeutral.QuasiIso :=
  toNeutral_quasiIso M.sector M.sign M.sign_zeroSector

theorem neutralToSector_quasiIso : M.neutralToSector.QuasiIso :=
  fromNeutral_quasiIso M.sector M.sign M.sign_zeroSector

/-- Followed by the inclusion into the unrooted model, the identification is
the zero summand inclusion (X l.3024–3027). -/
theorem inclNeutral_sectorToNeutral (x : M.zeroSectorInvariants.complex.V) :
    (M.inclNeutral.f (M.sectorToNeutral.f x)).val = sumIncl M.sector 0 x.val := rfl

/-- Restricted to the unrooted model, the neutral projection followed by the
identification reads the zero component (X l.3025–3027). -/
theorem neutralToSector_projectNeutral (z : M.unrooted.V) :
    (M.neutralToSector.f (M.projectNeutral.f z)).val = (sumProjHom M.sector 0).f z.val := by
  change (sumProjHom M.sector 0).f ((zeroProject M.sector).f z.val) = _
  rw [zeroProject_eq_sumIncl, sumProjHom_sumIncl]

end RootedModel

end ExoticS4.NeutralSewing
