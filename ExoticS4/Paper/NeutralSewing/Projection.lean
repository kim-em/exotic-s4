module

public import ExoticS4.Lib.Homological.Subcomplex
public import ExoticS4.Lib.Homological.GComplexInverse
public import ExoticS4.Paper.NeutralSewing.InterfaceCharge

/-!
# The neutral part of a rooted sewing model

Use the direct sum over the total quotient charge and then take the common
root-sign invariants (X l.2874–2909, 3046–3070). The geometric construction
of the summands, including the signed slot mates, is input to this interface.
-/

@[expose] public section

namespace ExoticS4.NeutralSewing

open GComplex

variable {k : Type} [CommRing k]

open Classical in
private theorem filter_zero_sumIncl {Γ : Type} [Zero Γ] (A : Γ → GComplex k)
    (γ : Γ) (x : (A γ).V) :
    DFinsupp.filter (fun j : Γ => j = 0) (sumIncl A γ x) =
      (if γ = 0 then sumIncl A γ x else 0) :=
  DFinsupp.filter_single (β := fun j => (A j).V) (fun j : Γ => j = 0) γ x

/-- A chain map that keeps precisely the zero component of a direct sum.
The index is the total quotient degree in the sewing application. -/
noncomputable def zeroProject {Γ : Type} [Zero Γ] (A : Γ → GComplex k) :
    Hom (sum Γ A) (sum Γ A) := by
  classical
  let p : (sum Γ A).V →ₗ[k] (sum Γ A).V :=
    DFinsupp.filterLinearMap k (fun j => (A j).V) (· = 0)
  exact
    { f := p
      comm := sum_ext fun γ x => by
        change DFinsupp.filter (fun j : Γ => j = 0) ((sum Γ A).d (sumIncl A γ x)) =
          (sum Γ A).d (DFinsupp.filter (fun j : Γ => j = 0) (sumIncl A γ x))
        rw [sum_d_incl, filter_zero_sumIncl, filter_zero_sumIncl]
        split
        · exact (sum_d_incl A γ x).symm
        · exact (map_zero _).symm
      deg_le := fun _ _ => sum_deg_le (A := A) fun γ x hx => by
        change DFinsupp.filter (fun j : Γ => j = 0) (sumIncl A γ x) ∈ (sum Γ A).deg _ _
        rw [filter_zero_sumIncl]
        split
        · exact sumIncl_mem A γ hx
        · exact zero_mem _ }

open Classical in
@[simp] theorem zeroProject_apply_sumIncl {Γ : Type} [Zero Γ] (A : Γ → GComplex k)
    (γ : Γ) (x : (A γ).V) :
    (zeroProject A).f (sumIncl A γ x) =
      (if γ = 0 then sumIncl A γ x else 0) :=
  filter_zero_sumIncl A γ x

theorem zeroProject_idem {Γ : Type} [Zero Γ] (A : Γ → GComplex k) (x : (sum Γ A).V) :
    (zeroProject A).f ((zeroProject A).f x) = (zeroProject A).f x := by
  exact LinearMap.congr_fun (sum_ext (f := (zeroProject A).f ∘ₗ (zeroProject A).f)
    (g := (zeroProject A).f) fun γ y => by
      by_cases h : γ = 0 <;> simp [h]) x

/-- The common fixed subcomplex of a family of bigrading-preserving chain maps. -/
noncomputable def fixedSubcomplex {A : GComplex k} {ι : Type}
    (action : ι → Hom A A) : Subcomplex A where
  carrier := ⨅ i, LinearMap.eqLocus (action i).f LinearMap.id
  sgn_mem x hx := (Submodule.mem_iInf _).mpr fun i => by
    have h : (action i).f x = x := (Submodule.mem_iInf _).mp hx i
    exact ((action i).sgn_apply x).trans (congrArg A.sgn h)
  d_mem x hx := (Submodule.mem_iInf _).mpr fun i => by
    have h : (action i).f x = x := (Submodule.mem_iInf _).mp hx i
    exact ((action i).comm_apply x).trans (congrArg A.d h)
  proj_mem p x hx := (Submodule.mem_iInf _).mpr fun i =>
    (LinearMap.congr_fun ((action i).proj_natural p) x).trans
      (congrArg (A.proj p) ((Submodule.mem_iInf _).mp hx i))

/-- Marked one-color rooted sewing. The two torus incidences and both adjacent
match coordinates determine the quotient. Sign generators are indexed by page
cuts and whole polygons, as in X l.3052–3070. The graded comparison with the
actual geometric coends is a construction obligation. -/
structure RootedModel (k : Type) [CommRing k] where
  /-- The page cuts carrying independent root signs. -/
  PageCut : Type
  /-- The page-interface cuffs carrying marked incidence offsets. -/
  Cuff : Type
  /-- The pants pieces incident to those cuffs. -/
  Pants : Type
  /-- The indices of the exterior polygon matches. -/
  Match : Type
  /-- The marked page incidences in the page quotient. -/
  pages : Interface Cuff Pants
  /-- The marked incidences of the exterior slots on the eight seams. -/
  exterior : Interface (Fin 11) (Fin 8)
  /-- The two adjacent match readings at each exterior slot. -/
  marks : Interface.MatchMarks (Fin 11) Match
  /-- The rooted chains of each total quotient degree. -/
  sector : SewingCharge pages exterior marks → GComplex k
  /-- The action of a page-cut or polygon root change on total charges. -/
  signCharge : PageCut ⊕ Fin 4 → SewingCharge pages exterior marks ≃+
    SewingCharge pages exterior marks
  /-- The corresponding chain action on the full rooted direct sum. -/
  sign : PageCut ⊕ Fin 4 → Hom (sum _ sector) (sum _ sector)
  sign_sector : ∀ s γ (x : (sector γ).V), ∃ y,
    (sign s).f (sumIncl sector γ x) = sumIncl sector (signCharge s γ) y
  sign_involution : ∀ s x, (sign s).f ((sign s).f x) = x
  sign_commute : ∀ s t x, (sign s).f ((sign t).f x) = (sign t).f ((sign s).f x)

namespace RootedModel

variable (M : RootedModel k)

/-- The total charge in X l.2763–2792. -/
noncomputable abbrev Charge := SewingCharge M.pages M.exterior M.marks

/-- The full rooted sewing chain model (X l.2905–2909). -/
noncomputable abbrev rooted : GComplex k := sum M.Charge M.sector

/-- The chain idempotent at total quotient charge zero (X l.3025–3027). -/
noncomputable abbrev project : Hom M.rooted M.rooted := zeroProject M.sector

/-- Root changes preserve the neutral projector (X l.2791–2792, 3068–3070). -/
theorem project_sign (s : M.PageCut ⊕ Fin 4) (x : M.rooted.V) :
    M.project.f ((M.sign s).f x) = (M.sign s).f (M.project.f x) := by
  apply LinearMap.congr_fun (f := M.project.f ∘ₗ (M.sign s).f)
    (g := (M.sign s).f ∘ₗ M.project.f) _ x
  apply sum_ext
  intro γ y
  obtain ⟨z, hz⟩ := M.sign_sector s γ y
  have hzero : M.signCharge s γ = 0 ↔ γ = 0 :=
    ⟨fun h => (M.signCharge s).injective (h.trans (map_zero _).symm),
      fun h => h.symm ▸ map_zero _⟩
  by_cases h : γ = 0 <;> simp [hz, hzero, h]

/-- Work in the sign-invariant model for the unrooted sewing (X l.3070). -/
noncomputable def unrootedSubcomplex : Subcomplex M.rooted := fixedSubcomplex M.sign

/-- The same sign invariants, with the additional condition of total charge zero
(X l.3046–3070). -/
noncomputable def neutralSubcomplex : Subcomplex M.rooted :=
  fixedSubcomplex fun s : Option (M.PageCut ⊕ Fin 4) => s.elim M.project M.sign

/-- The unrooted chain model (X l.3016–3018, 3070). -/
noncomputable abbrev unrooted : GComplex k := M.unrootedSubcomplex.complex

/-- The neutral chain model (X l.3025–3027, 3070). -/
noncomputable abbrev neutral : GComplex k := M.neutralSubcomplex.complex

/-- Inclusion of the sign-invariant zero component (X l.3024–3027). -/
noncomputable def inclNeutral : Hom M.neutral M.unrooted :=
  M.neutralSubcomplex.mapTo M.unrootedSubcomplex fun _ hx =>
    (Submodule.mem_iInf _).mpr fun s => (Submodule.mem_iInf _).mp hx (some s)

/-- Restrict the total quotient charge projection to sign invariants (X l.3025–3027). -/
noncomputable def projectNeutral : Hom M.unrooted M.neutral where
  f := (M.project.f ∘ₗ M.unrootedSubcomplex.carrier.subtype).codRestrict
    M.neutralSubcomplex.carrier fun x => (Submodule.mem_iInf _).mpr fun s => by
      cases s with
      | none => exact zeroProject_idem M.sector x.val
      | some s =>
        have hx : (M.sign s).f x.val = x.val := (Submodule.mem_iInf _).mp x.property s
        exact (M.project_sign s x.val).symm.trans (congrArg M.project.f hx)
  comm := LinearMap.ext fun x => Subtype.ext (M.project.comm_apply x.val)
  deg_le h q _ hx := M.project.deg_le h q hx

/-- The neutral projection retracts the inclusion already on chains (X l.3025–3027). -/
theorem project_include (x : M.neutral.V) :
    M.projectNeutral.f (M.inclNeutral.f x) = x :=
  Subtype.ext ((Submodule.mem_iInf _).mp x.property none)

end RootedModel
end ExoticS4.NeutralSewing
