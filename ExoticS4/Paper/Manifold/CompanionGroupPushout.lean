import ExoticS4.Paper.Manifold.SatelliteCompanion
import ExoticS4.Topology.Pi1.KnotBarPushout
import Mathlib.Data.Fin.VecNotation

/-!
# The cyclic pushout of the companion presentation

The ordered axis generators of (3.1), X l.980–1006, identify the two
positive powers of degrees 2 and p. The existing presentation is the pushout
of the two corresponding endomorphisms of the infinite cyclic group.
-/

open CategoryTheory Limits Multiplicative

namespace ExoticS4.KnotBar.Satellite.CompanionPushout

open ExoticS4.Pi1.KnotBarGroup (powers eq_powers)

private abbrev Z := Multiplicative ℤ
private abbrev positive : Z := ofAdd (1 : ℤ)

/-- The map of the oriented infinite cyclic group of degree n. -/
def degree (n : ℕ) : Z →* Z := powers (ofAdd (n : ℤ))

/-- The first axis of the companion presentation, with its positive parametrization. -/
def firstAxis (p : ℕ) : Z →* TorusKnotGroup p := powers (companionB p)

/-- The second axis of the companion presentation, with its positive parametrization. -/
def secondAxis (p : ℕ) : Z →* TorusKnotGroup p := powers (companionAxis p)

private theorem maps_agree {G : Type*} [Group G] {p : ℕ} (f g : Z →* G)
    (h : f.comp (degree 2) = g.comp (degree p)) :
    f positive ^ 2 = g positive ^ p := by
  have he := DFunLike.congr_fun h positive
  change f ((ofAdd (2 : ℤ)) ^ (1 : ℤ)) = g ((ofAdd (p : ℤ)) ^ (1 : ℤ)) at he
  rw [zpow_one, zpow_one] at he
  have hf := DFunLike.congr_fun (eq_powers f) (ofAdd (2 : ℤ))
  have hg := DFunLike.congr_fun (eq_powers g) (ofAdd (p : ℤ))
  simpa using hf.symm.trans (he.trans hg)

private def lift {G : Type*} [Group G] {p : ℕ} (f g : Z →* G)
    (h : f positive ^ 2 = g positive ^ p) : TorusKnotGroup p →* G :=
  PresentedGroup.toGroup (f := ![f positive, g positive]) fun w hw ↦ by
    rcases Set.mem_singleton_iff.mp hw with rfl
    simp [torusKnotRelator, h]

private theorem lift_firstAxis {G : Type*} [Group G] {p : ℕ} (f g : Z →* G)
    (h : f positive ^ 2 = g positive ^ p) : (lift f g h).comp (firstAxis p) = f := by
  refine (eq_powers ((lift f g h).comp (firstAxis p))).trans (Eq.trans ?_ (eq_powers f).symm)
  congr 1
  change lift f g h (companionB p ^ (1 : ℤ)) = f positive
  simp [lift, companionB]

private theorem lift_secondAxis {G : Type*} [Group G] {p : ℕ} (f g : Z →* G)
    (h : f positive ^ 2 = g positive ^ p) : (lift f g h).comp (secondAxis p) = g := by
  refine (eq_powers ((lift f g h).comp (secondAxis p))).trans (Eq.trans ?_ (eq_powers g).symm)
  congr 1
  change lift f g h (companionAxis p ^ (1 : ℤ)) = g positive
  simp [lift, companionAxis]

private theorem hom_ext {G : Type*} [Group G] {p : ℕ} {f g : TorusKnotGroup p →* G}
    (h₁ : f.comp (firstAxis p) = g.comp (firstAxis p))
    (h₂ : f.comp (secondAxis p) = g.comp (secondAxis p)) : f = g := by
  apply PresentedGroup.ext
  intro i
  fin_cases i
  · have h := DFunLike.congr_fun h₁ positive
    change f (companionB p ^ (1 : ℤ)) = g (companionB p ^ (1 : ℤ)) at h
    change f (companionB p) = g (companionB p)
    simpa only [zpow_one] using h
  · have h := DFunLike.congr_fun h₂ positive
    change f (companionAxis p ^ (1 : ℤ)) = g (companionAxis p ^ (1 : ℤ)) at h
    change f (companionAxis p) = g (companionAxis p)
    simpa only [zpow_one] using h

/-- The existing torus-knot presentation has the pushout universal property for the
two oriented cyclic maps of degrees 2 and p. -/
theorem isPushout (p : ℕ) :
    IsPushout (GrpCat.ofHom (degree 2)) (GrpCat.ofHom (degree p))
      (GrpCat.ofHom (firstAxis p)) (GrpCat.ofHom (secondAxis p)) := by
  let c₁ := GrpCat.ofHom (degree 2) ≫ GrpCat.ofHom (firstAxis p)
  let c₂ := GrpCat.ofHom (degree p) ≫ GrpCat.ofHom (secondAxis p)
  have hc : c₁ = c₂ := by
    apply GrpCat.hom_ext
    rw [eq_powers c₁.hom, eq_powers c₂.hom]
    congr 1
    change firstAxis p (degree 2 positive) = secondAxis p (degree p positive)
    simpa [degree, firstAxis, secondAxis] using companionB_sq_eq_axis_pow p
  let agree (s : PushoutCocone (GrpCat.ofHom (degree 2)) (GrpCat.ofHom (degree p))) :
      s.inl.hom positive ^ 2 = s.inr.hom positive ^ p :=
    maps_agree s.inl.hom s.inr.hom (congrArg GrpCat.Hom.hom s.condition)
  refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk hc
    (fun s ↦ GrpCat.ofHom (lift s.inl.hom s.inr.hom (agree s)))
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s f hf hg ↦ ?_))
  · exact GrpCat.hom_ext (lift_firstAxis s.inl.hom s.inr.hom (agree s))
  · exact GrpCat.hom_ext (lift_secondAxis s.inl.hom s.inr.hom (agree s))
  · apply GrpCat.hom_ext
    apply hom_ext
    · exact (congrArg GrpCat.Hom.hom hf).trans
        (lift_firstAxis s.inl.hom s.inr.hom (agree s)).symm
    · exact (congrArg GrpCat.Hom.hom hg).trans
        (lift_secondAxis s.inl.hom s.inr.hom (agree s)).symm

end ExoticS4.KnotBar.Satellite.CompanionPushout
