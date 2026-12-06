module

public import ExoticS4.Paper.Characters.Trace
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Finiteness from finitely many traces in an irreducible subgroup of SL₂ -/

public section

open Matrix

namespace ExoticS4.Characters.TranscendentalDensity

variable {K : Type*} [Field K]

local notation "SL₂" => SpecialLinearGroup (Fin 2) K
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

private theorem span_eq_top_of_no_line [IsAlgClosed K] (G : Subgroup SL₂)
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v) :
    Submodule.span K (Set.range (fun g : G => g.val.val)) = ⊤ := by
  let ρ : Representation K G (Fin 2 → K) :=
    Matrix.mulVecModuleEnd.comp (SpecialLinearGroup.coeMonoidHom.comp G.subtype)
  have hirr : Representation.IsIrreducible ρ := by
    apply (isSimpleOrder_iff _).mpr
    refine ⟨nontrivial_of_ne (⊥ : Subrepresentation ρ) ⊤
      (fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)), ?_⟩
    intro W
    by_contra! hW
    exact
      let U := W.toSubmodule
      have hb : U ≠ ⊥ := fun h => hW.1 (Subrepresentation.toSubmodule_injective h)
      have ht : U ≠ ⊤ := fun h => hW.2 (Subrepresentation.toSubmodule_injective h)
      have hpos : 0 < Module.finrank K U :=
        Nat.pos_of_ne_zero (fun h => hb (Submodule.finrank_eq_zero.mp h))
      have hlt : Module.finrank K U < 2 := by
        simpa [Module.finrank_fintype_fun_eq_card] using
          Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
      have hd : Module.finrank K U = 1 := by omega
      let ⟨v, hv, hv0⟩ := (U.ne_bot_iff).mp hb
      let u : U := ⟨v, hv⟩
      have hu : u ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
      have hspan : K ∙ u = ⊤ := (finrank_eq_one_iff_of_ne_zero u hu).mp hd
      hline ⟨v, hv0, fun g hg =>
        let w : U := ⟨g.val *ᵥ v, W.apply_mem_toSubmodule ⟨g, hg⟩ hv⟩
        let ⟨c, hc⟩ := (Submodule.span_singleton_eq_top_iff K u).mp hspan w
        ⟨c, (congrArg Subtype.val hc).symm⟩⟩
  exact eq_top_iff.mpr fun M _ =>
    let ⟨a, ha⟩ := IsSimpleModule.lsmul_surjective_of_isAlgClosed (A := MonoidAlgebra K G) K
      (show Module.End K ρ.asModule from Matrix.toLinAlgEquiv' M)
    have he : ρ.asAlgebraHom a = Matrix.toLinAlgEquiv' M :=
      LinearMap.ext fun v => congrArg (fun f : Module.End K ρ.asModule => f v) ha
    let φ := Matrix.toLinAlgEquiv'.symm.toAlgHom.comp ρ.asAlgebraHom
    have hM : φ a = M := by
      simp [φ, he]
    hM ▸ MonoidAlgebra.induction_on
      (motive := fun b => φ b ∈ Submodule.span K (Set.range (fun g : G => g.val.val))) a
      (fun g =>
        have hg : φ (MonoidAlgebra.of K G g) = g.val.val :=
          (congrArg Matrix.toLinAlgEquiv'.symm (ρ.asAlgebraHom_of g)).trans
            (Matrix.toLinAlgEquiv'.symm_apply_apply g.val.val)
        hg.symm ▸ Submodule.subset_span (R := K) (Set.mem_range_self g))
      (fun x y hx hy => by simpa only [map_add] using Submodule.add_mem _ hx hy)
      (fun c x hx => by simpa only [map_smul] using Submodule.smul_mem _ c hx)

/-- Finitely many trace values force an irreducible subgroup of SL₂ to be finite.
Burnside's theorem gives a spanning set of group matrices. Pairing with finitely
many of them under the trace recovers each element (X l.1195–1207). -/
theorem finite_of_finite_trace [IsAlgClosed K] (G : Subgroup SL₂)
    (hline : ¬ ∃ v : Fin 2 → K, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : K, g.val *ᵥ v = c • v)
    (htr : (Set.range fun g : G => SL2.tr g.val).Finite) : Finite G := by
  obtain ⟨t, hts, _, hspan, _⟩ :=
    Submodule.exists_finset_span_eq_linearIndepOn K (Set.range fun g : G => g.val.val)
  exact
    let T := Set.range (fun g : G => SL2.tr g.val)
    letI : Finite T := htr
    let f (g : G) (b : t) : T :=
      ⟨(b.val * g.val.val).trace,
        let ⟨a, ha⟩ := hts b.property
        ⟨a * g, congrArg (fun m : M₂ => (m * g.val.val).trace) ha⟩⟩
    Finite.of_injective f fun g h he =>
      Subtype.ext (Subtype.ext (Matrix.ext_iff_trace_mul_left.mpr fun b =>
        have hb : b ∈ Submodule.span K (↑t : Set M₂) := by
          simp [hspan, span_eq_top_of_no_line G hline]
        Submodule.span_induction
          (p := fun x _ => (x * g.val.val).trace = (x * h.val.val).trace)
          (fun x hx => congrArg (fun u : ∀ _ : t, T => (u ⟨x, hx⟩).val) he)
          (by simp)
          (fun x y _ _ hx hy => by simp only [add_mul, trace_add, hx, hy])
          (fun c x _ hx => by simp only [smul_mul_assoc, trace_smul, hx]) hb))


end ExoticS4.Characters.TranscendentalDensity
