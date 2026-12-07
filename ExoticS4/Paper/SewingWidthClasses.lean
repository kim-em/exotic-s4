module

public import ExoticS4.Paper.SewingWidthSupport
public import ExoticS4.Lib.Homological.DGCat.WidthLocalizing
public import ExoticS4.Lib.Homological.DGCat.RelativeStringClasses

/-!
# The word model and fixed-string classes at a marked width step

X 2224–2244 uses the unnormalized old-object bar for the enhanced quotient
and the disjoint symbol categories of F 3022–3033 for the relative terms.
Here the latter terms have canonical generating subgroups, including their
higher Tor degrees. A surviving subgroup has a new left-cap endpoint.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedInitialSewing

open DGCat Strict GComplex

variable {k : Type} [Field k] [CharZero k] {p₁ p₂ : ℕ} {K : KnotBarSphere p₁ p₂}
    {T : ThomModel} {F : FaceTheory k K.o K.cutY T} {pin : MatchedPin k K.bars}
    {Y : SweepFaceGeometry F} {P : InitialPageMarking K pin T} {S : MarkedInitialSewing Y P}
    {n : ℕ}

/-- Construct the quotient witness from a dg realization of the old-object
words under the original diagonal. Both the contractions and the induced
counit follow from the word model (X 2224–2228). -/
def GeometricWidthQuotient.ofWidthWords {Q : DGCat k} (π : DGFunctor (S.tupleStage (n + 1)) Q)
    (surj : Function.Surjective π.obj)
    (u : Bimodule.Hom (S.tupleCofiber n) π.quotientDiagonal)
    (hu : ∀ a b, (u.app a b).QuasiIso)
    (unit : ∀ a b z, (u.app a b).f (0, z) = (π.map a b).f z) :
    S.GeometricWidthQuotient n :=
  let J := S.tupleInclusion n
  have hJ : J.IsQuasiFullyFaithful := fun _ _ =>
    (GComplex.Hom.id _).quasiIso_of_bijective Function.bijective_id
  { target := Q
    projection := π
    generators := surj
    contract := fun c =>
      let a := J.obj c
      let d := π.obj a
      have old := J.widthDiagonal_acyclic_from_image hJ c a
      have vanishes : (Q.Hom d d).Acyclic := fun ξ =>
        let ⟨z, hz⟩ := (hu a a).2 ξ
        hz ▸ (old z ▸ map_zero _)
      vanishes.cycle_bounds _ (Q.id_closed d)
    induced := J.induced_of_widthWordModel hJ π u hu unit }

variable (V : S.GeometricWidthQuotient n) {symbols : DGCat k}
    (ρ : DGFunctor symbols V.target.cohomologyCategory)
    (hρ : RelativeString.DisjointVertices symbols)

local notation "M" => ρ.restrictRight V.pos.cohomology
local notation "L" => V.neg.cohomology

/-- The additive subgroup cut out by the fixed object string in the actual
derived relative term (F 3022–3033). -/
abbrev fixedStringClasses {i : ℕ} (s : Fin (i + 1) → symbols.Obj) :=
  (RelativeString.classOperator ρ L hρ M i ((RelativeString.tupleEquiv i).symm s)).range

omit [CharZero k] in
private theorem leftCap_acyclic {Q : DGCat k} (N : Q.LeftModule) (d : Q.Obj)
    (boundary : ∃ u, (Q.Hom d d).d u = Q.id d) : (N.obj d).Acyclic :=
  let ⟨u, hu⟩ := boundary
  acyclic_of_cycles_bound fun z hz =>
    ⟨N.actL d d u z, by simp only [N.d_actL, hu, hz, map_zero, add_zero, N.id_actL]⟩

/-- The left cap of a surviving fixed string lies at a new generator. Every
lift of its final vertex has the new width index (X 2237–2242). -/
theorem new_of_fixedStringClasses {i : ℕ} (s : Fin (i + 1) → symbols.Obj)
    (survives : Nontrivial (fixedStringClasses V ρ hρ s)) (x : (S.tupleStage (n + 1)).Obj)
    (lift : ρ.obj (s (Fin.last i)) = V.projection.obj x) : S.widthIndex x.val = n + 1 :=
  let t := (RelativeString.tupleEquiv i).symm s
  have last : ρ.obj (RelativeString.last t) = V.projection.obj x :=
    (congrArg ρ.obj (RelativeString.tupleEquiv_last t).symm).trans
      ((congrArg (fun f => ρ.obj (f (Fin.last i)))
        ((RelativeString.tupleEquiv i).apply_symm_apply s)).trans lift)
  have earlier (hx : S.widthIndex x.val ≤ n) : False :=
    let c : (S.tupleStage n).Obj := ⟨x.val, hx⟩
    let d := V.projection.obj x
    have vanish := leftCap_acyclic V.neg d (V.contract c)
    have zero := RelativeString.classOperator_zero_of_last ρ L hρ M i t (last ▸ vanish)
    have trivial : Subsingleton (fixedStringClasses V ρ hρ s) := ⟨fun a b =>
      Subtype.ext (let ⟨α, hα⟩ := a.property
                   let ⟨β, hβ⟩ := b.property
                   hα.symm.trans ((LinearMap.congr_fun zero α).trans
                     ((LinearMap.congr_fun zero β).symm.trans hβ)))⟩
    not_nontrivial_iff_subsingleton.mpr trivial survives
  Nat.le_antisymm x.property (Nat.lt_of_not_ge earlier)

/-- To test the actual quotient sewing it suffices to rule out each fixed-string
subgroup at a lift of its new final vertex (F 3022–3033, X 2237–2244). -/
theorem GeometricWidthQuotient.acyclic_of_fixedString
    (surj : Function.Surjective ρ.obj)
    (kill : ∀ i (s : Fin (i + 1) → symbols.Obj) (x : (S.tupleStage (n + 1)).Obj),
      ρ.obj (s (Fin.last i)) = V.projection.obj x → S.widthIndex x.val = n + 1 →
      Subsingleton (fixedStringClasses V ρ hρ s)) : (barTensor V.pos V.neg).Acyclic := by
  by_contra h
  obtain ⟨i, hi⟩ := DGFunctor.exists_nontrivial_graded_relativeTerm V.pos V.neg ρ surj h
  obtain ⟨ξ, hξ⟩ := @exists_ne _ hi 0
  obtain ⟨t, ht⟩ := RelativeString.exists_sum_classes ρ L hρ M i ξ
  apply hξ
  rw [← ht]
  apply Finset.sum_eq_zero
  intro v _
  let s := RelativeString.tupleEquiv i v
  obtain ⟨x, hx⟩ := V.generators (ρ.obj (s (Fin.last i)))
  have trivial : Subsingleton (fixedStringClasses V ρ hρ s) := by
    rcases subsingleton_or_nontrivial (fixedStringClasses V ρ hρ s) with h | h
    · exact h
    · exact kill i s x hx.symm (new_of_fixedStringClasses V ρ hρ s h x hx.symm)
  let η : fixedStringClasses V ρ hρ s := ⟨_, ξ, rfl⟩
  simpa only [η, s, Equiv.symm_apply_apply, Submodule.coe_zero] using
    congrArg Subtype.val (trivial.elim η 0)

variable {E : SweepTheory k F Y} {B : ∀ j, SweepTheory k (P.face j) (P.geometry j)}

/-- The geometric input at a nonzero fixed-string summand consists of its
signed actions and readings. The generation maps and the new vertex are
constructed on the relative terms (F 3022–3033, X 2237–2243). -/
def SignedWidthStrings.ofVertexActions {site : S.WidthSite} (surj : Function.Surjective ρ.obj)
    (A : ∀ i : ℕ, (Fin (i + 1) → symbols.Obj) → CommRingCat.{0})
    [∀ i s, Module (A i s) (fixedStringClasses V ρ hρ s)]
    (read : ∀ i s, Nontrivial (fixedStringClasses V ρ hρ s) →
      ∀ x : (S.tupleStage (n + 1)).Obj, S.widthIndex x.val = n + 1 →
        ρ.obj (s (Fin.last i)) = V.projection.obj x →
        Nonempty (SignedStringAt x.val site (A i s)
          (ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)) E B)) :
    SignedWidthStrings V site E B where
  symbols := symbols
  realization := ρ
  coversObjects := surj
  ring := A
  coefficient i s := ModuleCat.of (A i s) (fixedStringClasses V ρ hρ s)
  includeString _ s := (fixedStringClasses V ρ hρ s).subtype.toAddMonoidHom
  generates i := top_unique fun ξ _ =>
    let ⟨_, ht⟩ := RelativeString.exists_sum_classes ρ L hρ M i ξ
    ht ▸ AddSubgroup.sum_mem _ (fun t _ => (le_iSup
      (fun s => (fixedStringClasses V ρ hρ s).subtype.toAddMonoidHom.range)
      (RelativeString.tupleEquiv i t))
      ⟨⟨_, ⟨ξ, congrArg (fun v => RelativeString.classOperator ρ L hρ M i v ξ)
        ((RelativeString.tupleEquiv i).symm_apply_apply t)⟩⟩, rfl⟩)
  marked i s hs :=
    let ⟨x, hx⟩ := V.generators (ρ.obj (s (Fin.last i)))
    let width := new_of_fixedStringClasses V ρ hρ s hs x hx.symm
    ⟨Fin.last i, x, width, hx.symm, read i s hs x width hx.symm⟩

end ExoticS4.MarkedInitialSewing
