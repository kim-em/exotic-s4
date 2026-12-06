module

public import ExoticS4.Lib.Homological.Cohomology
public import Mathlib.Algebra.Colimit.Module

/-! # Filtered colimits of bigraded complexes

For a directed diagram of bidegree-zero chain maps, form the colimit on the
total modules. Its grading, differential and parity descend from the stages.
Cocycles and relations in cohomology are detected at finite stages
(F l.3155–3179, X l.6042–6063).
-/

public section

namespace ExoticS4.GComplex

open Module.DirectLimit

variable {k ι : Type} [CommRing k] [Preorder ι] [DecidableEq ι]

/-- A directed system with all transitions of bidegree zero. -/
structure DirectedComplex (k ι : Type) [CommRing k] [Preorder ι] where
  /-- The complex at stage `i`. -/
  stage : ι → GComplex k
  /-- The transition map for `i ≤ j`. -/
  transition : ∀ i j, i ≤ j → Hom (stage i) (stage j)
  directedSystem : DirectedSystem (fun i => (stage i).V)
    (fun {i j} h => (transition i j h).f)

namespace DirectedComplex

variable (P : DirectedComplex k ι)

private abbrev step := fun i j h => (P.transition i j h).f
private abbrev value := Module.DirectLimit (fun i => (P.stage i).V) P.step

private instance : DirectedSystem (fun i => (P.stage i).V) (fun {i j} h => P.step i j h) :=
  P.directedSystem

private noncomputable abbrev incl (i : ι) : (P.stage i).V →ₗ[k] P.value := of k ι _ P.step i

private noncomputable def differential : P.value →ₗ[k] P.value :=
  lift k ι _ P.step (fun i => P.incl i ∘ₗ (P.stage i).d)
    fun i j h x => by simp only [LinearMap.comp_apply, ← (P.transition i j h).comm_apply, of_f]

private noncomputable def parity : P.value →ₗ[k] P.value :=
  lift k ι _ P.step (fun i => P.incl i ∘ₗ (P.stage i).sgn)
    fun i j h x => by simp only [LinearMap.comp_apply, ← (P.transition i j h).sgn_apply, of_f]

private noncomputable def degree (p : ℤ × ℤ) : Submodule k P.value :=
  ⨆ i, ((P.stage i).deg p.1 p.2).map (P.incl i)

private noncomputable def projection (p : ℤ × ℤ) : P.value →ₗ[k] P.value :=
  lift k ι _ P.step (fun i => P.incl i ∘ₗ (P.stage i).proj p)
    fun i j h x => by simp only [LinearMap.comp_apply, ← (P.transition i j h).proj_apply, of_f]

private theorem incl_mem (i : ι) {p : ℤ × ℤ} {x : (P.stage i).V}
    (hx : x ∈ (P.stage i).deg p.1 p.2) : P.incl i x ∈ P.degree p :=
  (le_iSup (fun j => ((P.stage j).deg p.1 p.2).map (P.incl j)) i) ⟨x, hx, rfl⟩

private theorem degree_le (p : ℤ × ℤ) (W : Submodule k P.value)
    (h : ∀ i (x : (P.stage i).V), x ∈ (P.stage i).deg p.1 p.2 → P.incl i x ∈ W) :
    P.degree p ≤ W :=
  iSup_le fun i => Submodule.map_le_iff_le_comap.mpr (h i)

variable [Nonempty ι] [IsDirectedOrder ι]

private theorem degree_isInternal : DirectSum.IsInternal P.degree := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun p => ?_, top_unique fun z _ => ?_⟩
  · rw [Submodule.disjoint_def]
    intro z hz hz'
    have hp : P.degree p ≤ LinearMap.eqLocus (P.projection p) LinearMap.id :=
      P.degree_le p _ fun i x hx => by
        simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, projection, lift_of,
          LinearMap.comp_apply, (P.stage i).proj_of_mem p hx]
    have hq : (⨆ (q) (_ : q ≠ p), P.degree q) ≤ LinearMap.ker (P.projection p) :=
      iSup₂_le fun q hq => P.degree_le q _ fun i x hx => by
        simp only [LinearMap.mem_ker, projection, lift_of, LinearMap.comp_apply,
          (P.stage i).proj_of_mem_ne hq hx, map_zero]
    exact (hp hz).symm.trans (hq hz')
  · obtain ⟨i, x, rfl⟩ := exists_of z
    exact (P.stage i).mem_of_deg_le
      ((⨆ p, P.degree p).comap (P.incl i))
      (fun h q _ hx => le_iSup P.degree (h, q) (P.incl_mem i hx)) x

/-- The filtered chain colimit. The bidegree shifts, where needed, belong to
the stages. Each inclusion is of bidegree zero. -/
noncomputable def colimit : GComplex k where
  V := P.value
  deg h q := P.degree (h, q)
  d := P.differential
  sgn := P.parity
  isInternal := P.degree_isInternal
  d_sq := Module.DirectLimit.hom_ext fun i => LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, differential, lift_of,
      GComplex.d_d, map_zero]
  d_deg h q _ hx := P.degree_le (h, q) ((P.degree (h + 1, q)).comap P.differential)
    (fun i x hx => by
      simpa only [Submodule.mem_comap, differential, lift_of, LinearMap.comp_apply] using
        P.incl_mem i ((P.stage i).d_deg h q x hx)) hx
  sgn_deg h q _ hx := LinearMap.mem_eqLocus.mp
    (P.degree_le (h, q) (LinearMap.eqLocus P.parity ((Int.negOnePow h : ℤ) • LinearMap.id))
      (fun i x hx => by
        simp only [LinearMap.mem_eqLocus, parity, lift_of, LinearMap.comp_apply,
          (P.stage i).sgn_deg h q x hx, map_zsmul, LinearMap.smul_apply, LinearMap.id_apply]) hx)

/-- The inclusion of a bidegree-shifted numerator stage. -/
noncomputable def intoColimit (i : ι) : Hom (P.stage i) P.colimit where
  f := P.incl i
  comm := LinearMap.ext fun x => by
    change P.incl i ((P.stage i).d x) = P.differential (P.incl i x)
    simp only [differential, lift_of, LinearMap.comp_apply]
  deg_le _ _ _ hx := P.incl_mem i hx

/-- Numerators at a later stage represent the same point of the telescope. -/
theorem intoColimit_transition {i j : ι} (h : i ≤ j) (x : (P.stage i).V) :
    (P.intoColimit j).f ((P.transition i j h).f x) = (P.intoColimit i).f x := of_f

private abbrev cohomologyStep := fun i j h => (P.transition i j h).mapH

/-- The canonical cohomology comparison from the colimit of the stage
cohomologies. -/
noncomputable def cohomologyMap :
    Module.DirectLimit (fun i => (P.stage i).H) (fun i j h => (P.transition i j h).mapH) →ₗ[k]
      P.colimit.H :=
  lift k ι _ P.cohomologyStep (fun i => (P.intoColimit i).mapH) fun _ _ h ξ =>
    (Hom.mapH_comp _ _ ξ).symm.trans (Hom.mapH_congr (P.intoColimit_transition h) ξ)

/-- Taking a cohomology class commutes with inserting a stage in the
telescope (F l.3160–3166, l.3175–3179). -/
theorem cohomologyMap_bijective : Function.Bijective P.cohomologyMap := by
  have zero_only (ξ : _) (h : P.cohomologyMap ξ = 0) : ξ = 0 := by
    obtain ⟨i, u, rfl⟩ := exists_of ξ
    obtain ⟨x, hx, rfl⟩ := exists_cls u
    rw [cohomologyMap, lift_of, Hom.mapH_cls] at h
    obtain ⟨z, hz⟩ := (P.colimit.cls_eq_zero_iff_exists _ _).mp h
    obtain ⟨j, y, rfl⟩ := exists_of (show P.value from z)
    obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    let x' := (P.transition i m him).f x
    let y' := (P.transition j m hjm).f y
    change P.differential (P.incl j y) = P.incl i x at hz
    have e : P.incl m ((P.stage m).d y') = P.incl m x' := by
      calc
        P.incl m ((P.stage m).d y') = P.differential (P.incl m y') :=
          (P.intoColimit m).comm_apply y'
        _ = P.differential (P.incl j y) := congrArg P.differential
          (show P.incl m y' = P.incl j y from of_f (hij := hjm))
        _ = P.incl i x := hz
        _ = P.incl m x' := (of_f (hij := him)).symm
    obtain ⟨n, hmn, en⟩ := exists_eq_of_of_eq e
    have hn : (P.stage n).d ((P.transition m n hmn).f y') =
        (P.transition m n hmn).f x' :=
      ((P.transition m n hmn).comm_apply y').symm.trans en
    have hx' := (P.transition m n hmn).map_closed ((P.transition i m him).map_closed hx)
    calc
      of k ι _ P.cohomologyStep i ((P.stage i).cls x hx) =
          of k ι _ P.cohomologyStep m ((P.transition i m him).mapH ((P.stage i).cls x hx)) :=
        (of_f (hij := him)).symm
      _ = of k ι _ P.cohomologyStep n ((P.stage n).cls ((P.transition m n hmn).f x') hx') := by
        rw [← of_f (hij := hmn), Hom.mapH_cls, Hom.mapH_cls]
      _ = 0 := by rw [(cls_eq_zero_iff_exists _ _ _).mpr ⟨_, hn⟩, map_zero]
  refine ⟨fun x y h => sub_eq_zero.mp (zero_only (x - y) ?_), ?_⟩
  · rw [map_sub, h, sub_self]
  · intro ξ
    obtain ⟨z, hz, rfl⟩ := exists_cls ξ
    obtain ⟨i, x, rfl⟩ := exists_of (show P.value from z)
    have h : P.incl i ((P.stage i).d x) = 0 := ((P.intoColimit i).comm_apply x).trans hz
    obtain ⟨j, hij, hj⟩ := of.zero_exact h
    have hx : (P.stage j).d ((P.transition i j hij).f x) = 0 :=
      ((P.transition i j hij).comm_apply x).symm.trans hj
    refine ⟨of k ι _ P.cohomologyStep j ((P.stage j).cls _ hx), ?_⟩
    rw [cohomologyMap, lift_of, Hom.mapH_cls]
    exact P.colimit.cls_congr _ _ (of_f (hij := hij))

end DirectedComplex

end ExoticS4.GComplex
