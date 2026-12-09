/-
Paper X, Lemma 11.4: quantum-shift sorting and existence of the bottom quantum layer
(X l.6988-7001, 7058-7060).
-/
module

public import ExoticS4.Paper.Heart.QuantumLayer
public import ExoticS4.Lib.Homological.DGCat.ConeOctahedron

/-!
# Sorting a finite filtration by quantum shift

In the proof of Lemma X:11.4, the stack `W` (with the shift `⟨b⟩` removed) is filtered by
quantum shift, "with the smaller shifts first" (X 6988–6989):

"A morphism preserving quantum degree from a label shifted by `i ≤ a` to one shifted by
`j > a` would have unshifted quantum degree `i - j < 0`. Such Hom complexes vanish. By
semiorthogonality we may therefore sort a finite expression into a triangle with the shifts
`≤ a` first and those `> a` last." (X 6990–6994.)

`Heart/QuantumLayer.lean` proved that once such a triangle `B → W → C` is given, the bottom
layer `B` inherits the perverse lower bound `δ ≥ 0` from `W` and injects into `W` on `δ = 0`
cohomology, leaving the existence of the triangle unproved. This file proves that existence
from negative-quantum-degree vanishing alone, and wires the resulting triangle directly into
`SimpleFiltration.layer_cohGE`, `SimpleFiltration.layer_injective`, and `BottomLayer`.

* `DGCat.QuantumSemiorthogonal`: negative-quantum-degree vanishing
  `∀ μ ν h q, q < 0 → (P.Hom (L μ) (L ν)).Hdeg h q = ⊥` (X 6990–6992), deduced immediately
  from `PlanarBounds` (`PlanarBounds.quantumSemiorthogonal`) or from `CohHLE 0` and `CohGE 0`
  (`QuantumSemiorthogonal.of_cohHLE_cohGE`, `SimpleLabels.quantumSemiorthogonal`).
* `GComplex.conePullback`, `DGCat.LeftModule.conePullback`: the homotopy pullback of
  `M → cone ψ ← B`, used to assemble a submodule `B → M` one simple factor at a time while
  preserving the cone up to isomorphism.
* `DGCat.QuantumFiltration`: a finite filtration by shifted simples in nondecreasing quantum
  shift `t.2.2`.
* `DGCat.quantum_exchange`, `DGCat.QuantumFiltration.insert`, `DGCat.SimpleFiltration.sortQuantum`:
  **quantum-shift sorting** (X 6988–6996). Unlike perverse sorting (`Heart/PerverseSorting.lean`),
  when `t'.2.2 < t.2.2` the obstruction lies in strictly negative quantum degree `t'.2.2 - t.2.2`
  and always vanishes, so no cancellation occurs and the multiset of factors is preserved on
  the nose.
* `DGCat.QuantumFiltration.exists_triangle`, `DGCat.SimpleFiltration.exists_quantumTriangle`:
  **existence of the quantum triangle** (X 6992–6994). Every finite filtration by shifted
  simples splits at any cutoff `a : ℤ` into a triangle `B → W → cone u` with factors
  `l.filter (·.2.2 ≤ a)` on `B` and `l.filter (fun t => a < t.2.2)` on `cone u`.
* `DGCat.SimpleFiltration.lift_shiftedSimple_of_le`: universal factorization of maps from
  shifted simples of quantum shift `≤ a` through the bottom layer up to homotopy.
* `DGCat.SimpleFiltration.exists_bottomQuantumLayer`, `DGCat.SimpleFiltration.quantumLayer`,
  `DGCat.BottomLayer.ofQuantumTriangle`, `DGCat.BottomLayer.ofFiltration`,
  `DGCat.SimpleFiltration.exists_bottomLayer_of_simple`: unconditional bottom-layer packages
  wired directly into `QuantumLayer.lean` (X 6997–7001, 7058–7060).
-/

@[expose] public noncomputable section

namespace ExoticS4

open TensorProduct

/-! ### Homotopy pullback along a cone -/

namespace GComplex

variable {k : Type} [CommRing k] {A B M : GComplex k}

theorem conePullback_isInternal (A B : GComplex k) :
    DirectSum.IsInternal (fun p : ℤ × ℤ => (A.deg p.1 p.2).prod (B.deg p.1 p.2)) := by
  have h := cone_isInternal (A.bishift 1 0) B
  convert h using 2 with p
  simp

/-- The homotopy pullback of `M → cone f ← B` for `f : A → M` and `g : B → cone f`:
`A ⊕ B` with differential `(a, b) ↦ (d a - (g b).1, d b)`. Reducible so that its underlying
module is seen as `A.V × B.V`. -/
@[reducible] def conePullback (f : Hom A M) (g : Hom B (cone f)) : GComplex k where
  V := A.V × B.V
  deg h q := (A.deg h q).prod (B.deg h q)
  d := LinearMap.coprod (LinearMap.inl k A.V B.V ∘ₗ A.d)
    (LinearMap.prod (-(LinearMap.fst k A.V M.V ∘ₗ g.f)) B.d)
  sgn := LinearMap.prodMap A.sgn B.sgn
  isInternal := conePullback_isInternal A B
  d_sq := by
    refine LinearMap.ext fun (x : A.V × B.V) => ?_
    obtain ⟨a, b⟩ := x
    have hf := f.cone_fst_d g b
    have hstep : ∀ (u : A.V) (v : B.V),
        (LinearMap.coprod (LinearMap.inl k A.V B.V ∘ₗ A.d)
          (LinearMap.prod (-(LinearMap.fst k A.V M.V ∘ₗ g.f)) B.d)) (u, v) =
          (A.d u + -(g.f v).1, B.d v) := fun u v => by simp
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [hstep, hstep]
    refine Prod.ext ?_ (B.d_d b)
    change A.d (A.d a + -(g.f b).1) + -(g.f (B.d b)).1 = 0
    rw [map_add, map_neg, A.d_d, hf, zero_add, neg_neg, neg_add_cancel]
  d_deg := fun h q (x : A.V × B.V) hx => by
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := hx
    have hg : (g.f b).1 ∈ A.deg (h + 1) q := (g.deg_le h q hb).1
    have e : (LinearMap.coprod (LinearMap.inl k A.V B.V ∘ₗ A.d)
        (LinearMap.prod (-(LinearMap.fst k A.V M.V ∘ₗ g.f)) B.d)) (a, b) =
        (A.d a + -(g.f b).1, B.d b) := by simp
    rw [e]
    exact ⟨add_mem (A.d_deg h q a ha) (neg_mem hg), B.d_deg h q b hb⟩
  sgn_deg := fun h q (x : A.V × B.V) hx => by
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := hx
    simp only [LinearMap.prodMap_apply, Prod.smul_mk]
    rw [A.sgn_deg h q a ha, B.sgn_deg h q b hb]

theorem conePullback_d_apply (f : Hom A M) (g : Hom B (cone f)) (a : A.V) (b : B.V) :
    (conePullback f g).d ((a, b) : A.V × B.V) = ((A.d a - (g.f b).1, B.d b) : A.V × B.V) := by
  change (LinearMap.coprod (LinearMap.inl k A.V B.V ∘ₗ A.d)
    (LinearMap.prod (-(LinearMap.fst k A.V M.V ∘ₗ g.f)) B.d)) (a, b) = _
  simp [sub_eq_add_neg]

theorem mem_conePullback_deg (f : Hom A M) (g : Hom B (cone f)) {h q : ℤ} {a : A.V} {b : B.V} :
    ((a, b) : A.V × B.V) ∈ (conePullback f g).deg h q ↔ a ∈ A.deg h q ∧ b ∈ B.deg h q :=
  Iff.rfl

/-- The inclusion `A → conePullback f g`, `a ↦ (a, 0)`. -/
def conePullbackIncl (f : Hom A M) (g : Hom B (cone f)) : Hom A (conePullback f g) where
  f := LinearMap.inl k A.V B.V
  comm := by
    refine LinearMap.ext fun a => ?_
    change ((A.d a, (0 : B.V)) : A.V × B.V) = (conePullback f g).d (a, 0)
    rw [conePullback_d_apply, map_zero, map_zero, Prod.fst_zero, sub_zero]
  deg_le := fun _ _ _ ha => ⟨ha, zero_mem _⟩

/-- The projection `cone (conePullbackIncl f g) → B`, `(a₁, (a₂, b)) ↦ b`. -/
def conePullbackProj (f : Hom A M) (g : Hom B (cone f)) :
    Hom (cone (conePullbackIncl f g)) B where
  f := LinearMap.snd k A.V B.V ∘ₗ LinearMap.snd k A.V (A.V × B.V)
  comm := by
    refine LinearMap.ext fun (x : A.V × (A.V × B.V)) => ?_
    obtain ⟨a₁, a₂, b⟩ := x
    have hd : (cone (conePullbackIncl f g)).d ((a₁, (a₂, b)) : A.V × (A.V × B.V)) =
        ((-A.d a₁, ((a₁ + (A.d a₂ - (g.f b).1), B.d b) : A.V × B.V)) :
          A.V × (A.V × B.V)) := by
      rw [cone_d_apply, conePullback_d_apply]
      exact Prod.ext rfl (Prod.ext rfl (zero_add _))
    change (LinearMap.snd k A.V B.V ∘ₗ LinearMap.snd k A.V (A.V × B.V))
        ((cone (conePullbackIncl f g)).d (a₁, (a₂, b))) = B.d b
    rw [hd]
    rfl
  deg_le := fun _ _ x hx => hx.2.2

/-- The projection `cone (conePullbackIncl f g) → B` is a quasi-isomorphism. -/
theorem conePullbackProj_quasiIso (f : Hom A M) (g : Hom B (cone f)) :
    (conePullbackProj f g).QuasiIso := by
  have hd : ∀ (a₁ a₂ : A.V) (b : B.V),
      (cone (conePullbackIncl f g)).d ((a₁, (a₂, b)) : A.V × (A.V × B.V)) =
        ((-A.d a₁, ((a₁ + (A.d a₂ - (g.f b).1), B.d b) : A.V × B.V)) :
          A.V × (A.V × B.V)) := fun a₁ a₂ b => by
    rw [cone_d_apply, conePullback_d_apply]
    exact Prod.ext rfl (Prod.ext rfl (zero_add _))
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro ξ hξ
    obtain ⟨⟨a₁, a₂, b⟩, hc, rfl⟩ := exists_cls ξ
    rw [Hom.mapH_cls, cls_eq_zero_iff_exists] at hξ
    obtain ⟨b', hb'⟩ := hξ
    have hb'' : B.d b' = b := hb'
    have hc' := hc
    rw [hd] at hc'
    have h2 : a₁ + (A.d a₂ - (g.f b).1) = 0 := congrArg (fun t => t.2.1) hc'
    refine (cls_eq_zero_iff_exists _ _ hc).2
      ⟨((a₂ + (g.f b').1, ((0, b') : A.V × B.V)) : A.V × (A.V × B.V)), ?_⟩
    rw [hd, map_zero, map_add, neg_add, hb'']
    have hf := f.cone_fst_d g b'
    rw [hb''] at hf
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change -A.d a₂ + -A.d (g.f b').1 = a₁
      have hneg : -A.d (g.f b').1 = (g.f b).1 := hf.symm
      rw [hneg]
      have ha₁ : a₁ = (g.f b).1 + -A.d a₂ := by
        have := congrArg (fun z => z - (A.d a₂ - (g.f b).1)) h2
        simpa [sub_eq_add_neg, add_assoc] using this
      rw [ha₁, add_comm]
    · change a₂ + (g.f b').1 + (0 - (g.f b').1) = a₂
      abel
  · intro ξ
    obtain ⟨b, hb, rfl⟩ := exists_cls ξ
    have hc : (cone (conePullbackIncl f g)).d
        (((g.f b).1, ((0, b) : A.V × B.V)) : A.V × (A.V × B.V)) = 0 := by
      rw [hd, map_zero, zero_sub, add_neg_cancel, hb]
      have hf := f.cone_fst_d g b
      rw [hb, map_zero, Prod.fst_zero] at hf
      exact Prod.ext hf.symm rfl
    exact ⟨(cone (conePullbackIncl f g)).cls _ hc, rfl⟩

/-- The structure map `conePullback f g → M`, `(a, b) ↦ f a + (g b).2`. -/
def conePullbackMap (f : Hom A M) (g : Hom B (cone f)) : Hom (conePullback f g) M where
  f := LinearMap.coprod f.f (LinearMap.snd k A.V M.V ∘ₗ g.f)
  comm := by
    refine LinearMap.ext fun (x : A.V × B.V) => ?_
    obtain ⟨a, b⟩ := x
    have h2 := f.cone_snd_d g b
    change (LinearMap.coprod f.f (LinearMap.snd k A.V M.V ∘ₗ g.f))
        ((conePullback f g).d (a, b)) = M.d (f.f a + (g.f b).2)
    rw [conePullback_d_apply, LinearMap.coprod_apply, LinearMap.comp_apply, LinearMap.snd_apply,
      map_sub, f.comm_apply, h2, map_add]
    abel
  deg_le := fun h q (x : A.V × B.V) hx => by
    obtain ⟨a, b⟩ := x
    obtain ⟨ha, hb⟩ := hx
    exact add_mem (f.deg_le h q ha) (g.deg_le h q hb).2

/-- Reassociation `((a, b), m) ↦ (b, (a, m))` as an isomorphism
`cone (conePullbackMap f g) ≅ cone g`. -/
def conePullbackCone (f : Hom A M) (g : Hom B (cone f)) :
    Hom (cone (conePullbackMap f g)) (cone g) where
  f := LinearMap.prod
    (LinearMap.snd k A.V B.V ∘ₗ LinearMap.fst k (A.V × B.V) M.V)
    (LinearMap.prod
      (LinearMap.fst k A.V B.V ∘ₗ LinearMap.fst k (A.V × B.V) M.V)
      (LinearMap.snd k (A.V × B.V) M.V))
  comm := by
    refine LinearMap.ext fun (x : (A.V × B.V) × M.V) => ?_
    obtain ⟨⟨a, b⟩, m⟩ := x
    have h1 : (cone (conePullbackMap f g)).d (((a, b), m) : (A.V × B.V) × M.V) =
        (((-(A.d a - (g.f b).1), -B.d b), (f.f a + (g.f b).2) + M.d m) : (A.V × B.V) × M.V) := by
      rw [cone_d_apply, conePullback_d_apply]
      rfl
    have h2 := cone_cone_d_apply f g b a m
    change _ = (cone g).d ((b, ((a, m) : A.V × M.V)) : B.V × (A.V × M.V))
    rw [h2]
    change (((cone (conePullbackMap f g)).d (((a, b), m) : (A.V × B.V) × M.V)).1.2,
      ((((cone (conePullbackMap f g)).d (((a, b), m) : (A.V × B.V) × M.V)).1.1,
        ((cone (conePullbackMap f g)).d (((a, b), m) : (A.V × B.V) × M.V)).2) : A.V × M.V)) = _
    rw [h1]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change -(A.d a - (g.f b).1) = (g.f b).1 - A.d a
      abel
    · change f.f a + (g.f b).2 + M.d m = (g.f b).2 + (f.f a + M.d m)
      abel
  deg_le := fun h q (x : (A.V × B.V) × M.V) hx => by
    obtain ⟨⟨a, b⟩, m⟩ := x
    obtain ⟨⟨ha, hb⟩, hm⟩ := hx
    exact ⟨hb, ⟨ha, hm⟩⟩

theorem conePullbackCone_bijective (f : Hom A M) (g : Hom B (cone f)) :
    Function.Bijective (conePullbackCone f g).f := by
  constructor
  · rintro ⟨⟨a, b⟩, m⟩ ⟨⟨a', b'⟩, m'⟩ h
    have h1 : b = b' := congrArg Prod.fst h
    have h2 : a = a' := congrArg (fun t => t.2.1) h
    have h3 : m = m' := congrArg (fun t => t.2.2) h
    rw [h1, h2, h3]
  · rintro ⟨b, ⟨a, m⟩⟩
    exact ⟨((a, b), m), rfl⟩

theorem conePullbackCone_quasiIso (f : Hom A M) (g : Hom B (cone f)) :
    (conePullbackCone f g).QuasiIso :=
  Hom.quasiIso_of_bijective _ (conePullbackCone_bijective f g)

end GComplex

namespace DGCat

section ZeroAndPullback

variable {k : Type} [CommRing k] {C : DGCat k}

/-- The zero left module over `C`, assigning the zero complex to every object. -/
def LeftModule.zero (C : DGCat k) : C.LeftModule where
  obj _ := GComplex.ofModule PUnit
  act _ _ :=
    { f := 0
      comm := by
        refine TensorProduct.ext' fun _ _ => ?_
        exact Subsingleton.elim (α := PUnit) _ _
      deg_le := fun _ _ _ _ => zero_mem _ }
  id_act _ _ := Subsingleton.elim (α := PUnit) _ _
  act_act _ _ _ _ _ _ := Subsingleton.elim (α := PUnit) _ _

theorem LeftModule.zero_acyclic (C : DGCat k) (c : C.Obj) :
    ((LeftModule.zero C).obj c).Acyclic := by
  intro ξ
  obtain ⟨x, hx, rfl⟩ := GComplex.exists_cls ξ
  obtain rfl : x = 0 := Subsingleton.elim (α := PUnit) x 0
  exact GComplex.cls_congr _ _ _ rfl

/-- The unique zero morphism from the zero left module to `M`. -/
def LeftModule.zeroHom (M : C.LeftModule) : (LeftModule.zero C).Hom M where
  app _ :=
    { f := 0
      comm := by
        refine LinearMap.ext fun _ => ?_
        simp
      deg_le := fun _ _ _ _ => zero_mem _ }
  natural _ _ _ _ := by
    change (0 : (M.obj _).V) = M.actL _ _ _ 0
    rw [map_zero]

/-- The componentwise action on the homotopy pullback `S ⊕ B`. -/
def LeftModule.conePullbackAct (S B : C.LeftModule) (a b : C.Obj) :
    (C.Hom a b).V →ₗ[k] (S.obj a).V × (B.obj a).V →ₗ[k] (S.obj b).V × (B.obj b).V :=
  LinearMap.mk₂ k (fun r p => (S.actL a b r p.1, B.actL a b r p.2))
    (by intros; simp [map_add]) (by intros; simp [map_smul])
    (by intros; simp [map_add]) (by intros; simp [map_smul])

theorem LeftModule.conePullbackAct_apply (S B : C.LeftModule) (a b : C.Obj) (r : (C.Hom a b).V)
    (s : (S.obj a).V) (x : (B.obj a).V) :
    S.conePullbackAct B a b r (s, x) = (S.actL a b r s, B.actL a b r x) := rfl

/-- The left module action on `GComplex.conePullback (ψ.app _) (u.app _)`, as a chain map. -/
def LeftModule.conePullbackActHom {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) (a b : C.Obj) :
    GComplex.Hom ((C.Hom a b).tensor (GComplex.conePullback (ψ.app a) (u.app a)))
      (GComplex.conePullback (ψ.app b) (u.app b)) where
  f := TensorProduct.lift (S.conePullbackAct B a b)
  comm := by
    refine TensorProduct.ext' fun r p => ?_
    obtain ⟨s, x⟩ := p
    have hu : ((u.app b).f (B.actL a b r x)).1 =
        S.actL a b ((C.Hom a b).sgn r) ((u.app a).f x).1 := by
      have h1 : (u.app b).f (B.actL a b r x) = (LeftModule.cone ψ).actL a b r ((u.app a).f x) :=
        u.natural a b r x
      have h2 := LeftModule.cone_actL' ψ a b r ((u.app a).f x).1 ((u.app a).f x).2
      exact congrArg Prod.fst (h1.trans h2)
    have hda : (GComplex.conePullback (ψ.app a) (u.app a)).d ((s, x) : (S.obj a).V × (B.obj a).V) =
        (((S.obj a).d s - ((u.app a).f x).1, (B.obj a).d x) : (S.obj a).V × (B.obj a).V) :=
      GComplex.conePullback_d_apply (ψ.app a) (u.app a) s x
    have hdb : (GComplex.conePullback (ψ.app b) (u.app b)).d
        ((S.actL a b r s, B.actL a b r x) : (S.obj b).V × (B.obj b).V) =
        (((S.obj b).d (S.actL a b r s) - ((u.app b).f (B.actL a b r x)).1,
          (B.obj b).d (B.actL a b r x)) : (S.obj b).V × (B.obj b).V) :=
      GComplex.conePullback_d_apply (ψ.app b) (u.app b) (S.actL a b r s) (B.actL a b r x)
    change TensorProduct.lift (S.conePullbackAct B a b)
        ((C.Hom a b).d r ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V) +
          (C.Hom a b).sgn r ⊗ₜ[k]
            ((GComplex.conePullback (ψ.app a) (u.app a)).d (s, x) : (S.obj a).V × (B.obj a).V)) =
      (GComplex.conePullback (ψ.app b) (u.app b)).d
        (TensorProduct.lift (S.conePullbackAct B a b)
          (r ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V)))
    rw [map_add, hda, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      TensorProduct.lift.tmul, S.conePullbackAct_apply, S.conePullbackAct_apply,
      S.conePullbackAct_apply, hdb, hu]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, S.d_actL, map_sub]
      abel
    · simp only [Prod.snd_add, B.d_actL]
  deg_le := fun h q z hz => by
    refine GComplex.tensorDeg_le (C.Hom a b) (GComplex.conePullback (ψ.app a) (u.app a))
      (S := ((GComplex.conePullback (ψ.app b) (u.app b)).deg h q).comap
        (TensorProduct.lift (S.conePullbackAct B a b))) (fun h₁ q₁ r p hr hp => ?_) hz
    obtain ⟨s, x⟩ := p
    obtain ⟨hs, hx⟩ := (GComplex.mem_conePullback_deg (ψ.app a) (u.app a)).1 hp
    change TensorProduct.lift (S.conePullbackAct B a b)
        (r ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V)) ∈
      (GComplex.conePullback (ψ.app b) (u.app b)).deg h q
    rw [TensorProduct.lift.tmul, S.conePullbackAct_apply]
    exact (GComplex.mem_conePullback_deg (ψ.app b) (u.app b)).2
      ⟨S.actL_mem a b hr hs (by ring) (by ring), B.actL_mem a b hr hx (by ring) (by ring)⟩

/-- **Homotopy pullback of left modules** along `M → cone ψ ← B`: an extension of `B` by `S`
mapping to `M` with cone isomorphic to `cone u`. -/
def LeftModule.conePullback {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) : C.LeftModule where
  obj c := GComplex.conePullback (ψ.app c) (u.app c)
  act a b := LeftModule.conePullbackActHom ψ u a b
  id_act := fun a p => by
    obtain ⟨s, x⟩ := p
    change TensorProduct.lift (S.conePullbackAct B a a)
      (C.id a ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V)) = (s, x)
    rw [TensorProduct.lift.tmul, S.conePullbackAct_apply, S.id_actL, B.id_actL]
  act_act := fun a b c f g p => by
    obtain ⟨s, x⟩ := p
    change TensorProduct.lift (S.conePullbackAct B b c) (g ⊗ₜ[k]
        (TensorProduct.lift (S.conePullbackAct B a b)
          (f ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V)))) =
      TensorProduct.lift (S.conePullbackAct B a c)
        (C.compL a b c g f ⊗ₜ[k] ((s, x) : (S.obj a).V × (B.obj a).V))
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul,
      S.conePullbackAct_apply, S.conePullbackAct_apply, S.conePullbackAct_apply,
      S.actL_actL, B.actL_actL]

/-- The inclusion `S → conePullback ψ u`. -/
def LeftModule.conePullbackIncl {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) : S.Hom (LeftModule.conePullback ψ u) where
  app c := GComplex.conePullbackIncl (ψ.app c) (u.app c)
  natural a b r s := by
    change ((S.actL a b r s, (0 : (B.obj b).V)) : (S.obj b).V × (B.obj b).V) =
      (S.actL a b r s, B.actL a b r 0)
    rw [map_zero]

/-- The quasi-isomorphism `cone (conePullbackIncl ψ u) → B`. -/
def LeftModule.conePullbackProj {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) :
    (LeftModule.cone (LeftModule.conePullbackIncl ψ u)).Hom B where
  app c := GComplex.conePullbackProj (ψ.app c) (u.app c)
  natural _ _ _ x := by
    obtain ⟨_, _, _⟩ := x
    rfl

theorem LeftModule.conePullbackProj_quasiIso {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) (c : C.Obj) :
    ((LeftModule.conePullbackProj ψ u).app c).QuasiIso :=
  GComplex.conePullbackProj_quasiIso (ψ.app c) (u.app c)

/-- The structure map `conePullback ψ u → M`. -/
def LeftModule.conePullbackMap {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) : (LeftModule.conePullback ψ u).Hom M where
  app c := GComplex.conePullbackMap (ψ.app c) (u.app c)
  natural a b r p := by
    obtain ⟨s, x⟩ := p
    have hu : ((u.app b).f (B.actL a b r x)).2 = M.actL a b r ((u.app a).f x).2 := by
      have h1 : (u.app b).f (B.actL a b r x) = (LeftModule.cone ψ).actL a b r ((u.app a).f x) :=
        u.natural a b r x
      have h2 := LeftModule.cone_actL' ψ a b r ((u.app a).f x).1 ((u.app a).f x).2
      exact congrArg Prod.snd (h1.trans h2)
    change (ψ.app b).f (S.actL a b r s) + ((u.app b).f (B.actL a b r x)).2 =
      M.actL a b r ((ψ.app a).f s + ((u.app a).f x).2)
    rw [ψ.app_actL, hu, map_add]

/-- The isomorphism `cone (conePullbackMap ψ u) ≅ cone u`. -/
def LeftModule.conePullbackCone {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) :
    (LeftModule.cone (LeftModule.conePullbackMap ψ u)).Hom (LeftModule.cone u) where
  app c := GComplex.conePullbackCone (ψ.app c) (u.app c)
  natural _ _ _ x := by
    obtain ⟨⟨_, _⟩, _⟩ := x
    rfl

theorem LeftModule.conePullbackCone_quasiIso {S B M : C.LeftModule} (ψ : S.Hom M)
    (u : B.Hom (LeftModule.cone ψ)) (c : C.Obj) :
    ((LeftModule.conePullbackCone ψ u).app c).QuasiIso :=
  GComplex.conePullbackCone_quasiIso (ψ.app c) (u.app c)

end ZeroAndPullback

/-! ### Quantum semiorthogonality (X 6990–6992) -/

section Semiorthogonal

variable {k : Type} [CommRing k]

/-- **Quantum semiorthogonality** (X 6990–6992): Hom complexes between the labels `L` vanish
in strictly negative quantum degrees `q < 0`. "A morphism preserving quantum degree from a
label shifted by `i ≤ a` to one shifted by `j > a` would have unshifted quantum degree
`i - j < 0`. Such Hom complexes vanish." -/
structure QuantumSemiorthogonal (C : DGCat k) {ι : Type} (L : ι → C.Obj) : Prop where
  /-- Cohomology vanishes in every bidegree `(h, q)` with `q < 0`. -/
  hom_q_neg_eq_bot : ∀ μ ν (h q : ℤ), q < 0 → (C.Hom (L μ) (L ν)).Hdeg h q = ⊥

variable {C : DGCat k} {ι : Type} {L : ι → C.Obj}

/-- Negative-quantum-degree vanishing follows from `h ≤ 0` and `δ ≥ 0` bounds on Hom. -/
theorem QuantumSemiorthogonal.of_cohHLE_cohGE
    (hH : ∀ μ ν, (C.Hom (L μ) (L ν)).CohHLE 0) (hδ : ∀ μ ν, (C.Hom (L μ) (L ν)).CohGE 0) :
    C.QuantumSemiorthogonal L :=
  ⟨fun μ ν h q hq => by
    by_cases hh : 0 < h
    · exact hH μ ν h q hh
    · exact (hδ μ ν).Hdeg_eq_bot (by omega)⟩

/-- Planar bounds (Proposition X:7.2(1)) immediately imply quantum semiorthogonality. -/
theorem PlanarBounds.quantumSemiorthogonal (PB : C.PlanarBounds L) :
    C.QuantumSemiorthogonal L :=
  ⟨fun μ ν _ _ hq => PB.eq_bot_of_q_neg μ ν hq⟩

/-- Simple labels with `h ≤ 0` Hom bounds satisfy quantum semiorthogonality. -/
theorem SimpleLabels.quantumSemiorthogonal (S : C.SimpleLabels L)
    (hH : ∀ μ ν, (C.Hom (L μ) (L ν)).CohHLE 0) : C.QuantumSemiorthogonal L :=
  QuantumSemiorthogonal.of_cohHLE_cohGE hH S.lower

end Semiorthogonal

/-! ### Quantum-sorted filtrations and quantum exchange (X 6988–6996) -/

section QuantumSorting

variable {k : Type} [Field k] {P : DGCat k} {ι : Type} {L : ι → P.Obj}

/-- Under quantum semiorthogonality, a shifted simple `L μ⟨a, b⟩` has no cohomology at any
simple `L ν` in quantum degrees strictly below `b`. -/
theorem QuantumSemiorthogonal.shiftedSimple_Hdeg_eq_bot (Q : P.QuantumSemiorthogonal L)
    (t : ShiftLabel ι) (ν : ι) {h q : ℤ} (hq : q < t.2.2) :
    ((shiftedSimple L t).obj (L ν)).Hdeg h q = ⊥ :=
  Q.hom_q_neg_eq_bot t.1 ν (h - t.2.1) (q - t.2.2) (by omega)

/-- A filtered module whose factors all have quantum shift strictly greater than `q` has no
cohomology at any simple in quantum degree `q`. -/
theorem SimpleFiltration.Hdeg_eq_bot_of_q_lt (Q : P.QuantumSemiorthogonal L) {sorted : Bool}
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L sorted l e M) (ν : ι) {h q : ℤ} (hl : ∀ t ∈ l, q < t.2.2) :
    (M.obj (L ν)).Hdeg h q = ⊥ :=
  F.Hdeg_eq_bot (L ν) fun t ht => Q.shiftedSimple_Hdeg_eq_bot t ν (hl t ht)

variable (L) in
/-- **A quantum-sorted finite filtration by shifted simples** (X 6988–6996): the left module
`M` has a finite filtration by shifted simples `Hom(L μ, -)⟨a, b⟩` with factors `l`, in
nondecreasing quantum shift `b` with all quantum shifts at least `e`. -/
inductive QuantumFiltration : Multiset (ShiftLabel ι) → ℤ → P.LeftModule → Prop
  | zero {e : ℤ} {M : P.LeftModule} (h : ∀ c, (M.obj c).Acyclic) :
      QuantumFiltration 0 e M
  | step {e : ℤ} {M : P.LeftModule} {l : Multiset (ShiftLabel ι)} (t : ShiftLabel ι)
      (ψ : (shiftedSimple L t).Hom M) (ht : t.2.2 = e)
      (hQ : QuantumFiltration l e (LeftModule.cone ψ)) :
      QuantumFiltration (t ::ₘ l) e M
  | mono {e e' : ℤ} {M : P.LeftModule} {l : Multiset (ShiftLabel ι)} (he : e ≤ e')
      (h : QuantumFiltration l e' M) : QuantumFiltration l e M

namespace QuantumFiltration

variable {l : Multiset (ShiftLabel ι)} {e : ℤ} {M M' : P.LeftModule}

/-- Forgetting the quantum order yields an unsorted `SimpleFiltration` with the same factors. -/
theorem toSimpleFiltration (F : QuantumFiltration L l e M) (e' : ℤ) :
    SimpleFiltration L false l e' M := by
  induction F with
  | zero h => exact .zero h
  | step t ψ _ _ ih => exact .step t ψ (fun hf => absurd hf Bool.false_ne_true) ih
  | mono _ _ ih => exact ih

/-- Quantum-sorted filtrations transport forward along objectwise quasi-isomorphisms. -/
theorem of_quasiIso (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (F : QuantumFiltration L l e M) : QuantumFiltration L l e M' := by
  induction F generalizing M' with
  | zero h => exact .zero fun c => (φ.app c).acyclic_of_quasiIso (hφ c) (h c)
  | step t ψ ht _ ih =>
    exact .step t (φ.comp ψ) ht
      (ih (LeftModule.conePush ψ φ) (LeftModule.conePush_quasiIso ψ φ hφ))
  | mono he _ ih => exact .mono he (ih φ hφ)

/-- Quantum-sorted filtrations transport backward along objectwise quasi-isomorphisms. -/
theorem of_quasiIso' (φ : M.Hom M') (hφ : ∀ c, (φ.app c).QuasiIso)
    (F : QuantumFiltration L l e M') : QuantumFiltration L l e M := by
  induction F generalizing M with
  | zero h => exact .zero fun c => (φ.app c).acyclic_of_quasiIso' (hφ c) (h c)
  | step t ψ' ht _ ih =>
    obtain ⟨m, w, hm, hmdeg, hwdeg, hw⟩ := (φ.app (L t.1)).exists_lift_of_quasiIso (hφ _)
      ψ'.unitImage_closed ψ'.unitImage_mem
    let ψ : (shiftedSimple L t).Hom M := M.ofShiftedElement (L t.1) t.2.1 t.2.2 m hm hmdeg
    have hu : (φ.comp ψ).unitImage = (φ.app (L t.1)).f m := by
      change (φ.app (L t.1)).f (M.actL (L t.1) (L t.1) (P.id (L t.1)) m) = _
      rw [M.id_actL]
    let Θ := LeftModule.coneHomotopy (φ.comp ψ) ψ' (-w)
      (by rw [map_neg, hw, hu, neg_sub]) (neg_mem hwdeg)
    exact .step t ψ ht (ih (Θ.comp (LeftModule.conePush ψ φ)) fun c =>
      GComplex.Hom.quasiIso_comp (LeftModule.conePush_quasiIso ψ φ hφ c)
        (LeftModule.coneHomotopy_quasiIso _ _ _ _ _ c))
  | mono he _ ih => exact .mono he (ih φ hφ)

/-- A quantum-sorted filtration is empty, or starts with a factor of lowest quantum shift. -/
theorem cases (F : QuantumFiltration L l e M) :
    (l = 0 ∧ ∀ c, (M.obj c).Acyclic) ∨
      ∃ (t : ShiftLabel ι) (l₁ : Multiset (ShiftLabel ι)) (ψ : (shiftedSimple L t).Hom M),
        l = t ::ₘ l₁ ∧ e ≤ t.2.2 ∧ QuantumFiltration L l₁ t.2.2 (LeftModule.cone ψ) := by
  induction F with
  | zero h => exact Or.inl ⟨rfl, h⟩
  | step t ψ ht hQ _ =>
    refine Or.inr ⟨t, _, ψ, rfl, ht.ge, ?_⟩
    rw [ht]
    exact hQ
  | mono he _ ih =>
    rcases ih with h | ⟨t, l₁, ψ, hl, hle, hQ⟩
    · exact Or.inl h
    · exact Or.inr ⟨t, l₁, ψ, hl, he.trans hle, hQ⟩

/-- Every factor of a quantum-sorted filtration has quantum shift at least its lower bound. -/
theorem le_qshift (F : QuantumFiltration L l e M) : ∀ t ∈ l, e ≤ t.2.2 := by
  induction F with
  | zero _ => intro t ht; simp at ht
  | step t _ ht _ ih =>
    intro t' ht'
    rcases Multiset.mem_cons.1 ht' with rfl | h
    · exact ht.ge
    · exact ih t' h
  | mono he _ ih => exact fun t ht => he.trans (ih t ht)

/-- The lower bound of a quantum-sorted filtration can be raised to any lower bound of its
factors. -/
theorem tighten (F : QuantumFiltration L l e M) {e₀ : ℤ} (hl : ∀ t ∈ l, e₀ ≤ t.2.2) :
    QuantumFiltration L l e₀ M := by
  induction F with
  | zero h => exact .zero h
  | step t ψ ht hQ _ =>
    have hle : e₀ ≤ t.2.2 := hl t (Multiset.mem_cons_self t _)
    exact .mono (by omega) (.step t ψ ht hQ)
  | mono _ _ ih => exact ih hl

end QuantumFiltration

/-- **Single-step quantum exchange** (X 6990–6994). Given `ψ : S → M` and `ψ' : S' → cone ψ`
where `S'` has strictly smaller quantum shift than `S`, the obstruction to lifting `ψ'` to `M`
lies in strictly negative quantum degree `t'.2.2 - t.2.2 < 0` and therefore vanishes. Hence
`ψ'` lifts to a submodule `ψ'' : S' → M` whose double cone `cone (coneIncl ψ'' ∘ ψ)` is
quasi-isomorphic to `cone ψ'`. -/
theorem quantum_exchange (Q : P.QuantumSemiorthogonal L) {M : P.LeftModule}
    {t t' : ShiftLabel ι} (hlt : t'.2.2 < t.2.2)
    (ψ : (shiftedSimple L t).Hom M) (ψ' : (shiftedSimple L t').Hom (LeftModule.cone ψ)) :
    ∃ (ψ'' : (shiftedSimple L t').Hom M)
      (Φ : (LeftModule.cone ψ').Hom (LeftModule.cone ((LeftModule.coneIncl ψ'').comp ψ))),
      ∀ c, (Φ.app c).QuasiIso := by
  obtain ⟨μ, a, b⟩ := t
  obtain ⟨μ', a', b'⟩ := t'
  have hlt' : b' < b := hlt
  obtain ⟨p₀, hp₀def⟩ : ∃ p₀ : (P.Hom (L μ) (L μ')).V,
      p₀ = (show (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V from ψ'.unitImage).1 := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀def⟩ : ∃ r₀ : (M.obj (L μ')).V,
      r₀ = (show (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V from ψ'.unitImage).2 := ⟨_, rfl⟩
  have hu : ψ'.unitImage = ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) := by
    rw [hp₀def, hr₀def]
    rfl
  have hcl : (GComplex.cone (ψ.app (L μ'))).d
      ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = 0 := by
    rw [← hu]
    exact ψ'.unitImage_closed
  have hdeg : ((p₀, r₀) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) ∈
      (GComplex.cone (ψ.app (L μ'))).deg a' b' := by
    rw [← hu]
    exact ψ'.unitImage_mem
  rw [GComplex.cone_d_apply] at hcl
  have hp₀ : (P.Hom (L μ) (L μ')).d p₀ = 0 := neg_eq_zero.mp (congrArg Prod.fst hcl)
  have hr₀ : (ψ.app (L μ')).f p₀ + (M.obj (L μ')).d r₀ = 0 := congrArg Prod.snd hcl
  have hp₀deg : p₀ ∈ (P.Hom (L μ) (L μ')).deg (a' + 1 - a) (b' - b) := hdeg.1
  have hr₀deg : r₀ ∈ (M.obj (L μ')).deg a' b' := hdeg.2
  have hz : (P.Hom (L μ) (L μ')).cls p₀ hp₀ = 0 := by
    have hmem := (P.Hom (L μ) (L μ')).cls_mem_Hdeg hp₀ hp₀deg
    rw [Q.hom_q_neg_eq_bot μ μ' (a' + 1 - a) (b' - b) (by omega)] at hmem
    exact (Submodule.mem_bot k).1 hmem
  obtain ⟨w, hw⟩ := ((P.Hom (L μ) (L μ')).cls_eq_zero_iff_exists p₀ hp₀).1 hz
  obtain ⟨w₀, hw₀deg, hw₀⟩ := (P.Hom (L μ) (L μ')).exists_primitive_of_mem_deg hp₀deg w hw
  have hw₀deg' : w₀ ∈ (P.Hom (L μ) (L μ')).deg (a' - a) (b' - b) := by
    rw [show a' - a = a' + 1 - a - 1 by ring]
    exact hw₀deg
  have hψw : (M.obj (L μ')).d ((ψ.app (L μ')).f w₀) = (ψ.app (L μ')).f p₀ := by
    rw [← hw₀]
    exact ((ψ.app (L μ')).comm_apply w₀).symm
  have hm' : (M.obj (L μ')).d (r₀ + (ψ.app (L μ')).f w₀) = 0 := by
    rw [map_add, hψw, add_comm]
    exact hr₀
  have hm'deg : r₀ + (ψ.app (L μ')).f w₀ ∈ (M.obj (L μ')).deg a' b' :=
    add_mem hr₀deg ((ψ.app (L μ')).map_mem_deg
      (show w₀ ∈ (((P.yoneda (L μ)).bishift a b).obj (L μ')).deg a' b' from hw₀deg'))
  let ψ'' : (shiftedSimple L (μ', a', b')).Hom M :=
    M.ofShiftedElement (L μ') a' b' (r₀ + (ψ.app (L μ')).f w₀) hm' hm'deg
  have hu'' : ((LeftModule.coneIncl ψ).comp ψ'').unitImage =
      (((0 : (P.Hom (L μ) (L μ')).V), r₀ + (ψ.app (L μ')).f w₀) :
        (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) := by
    change (((0 : (P.Hom (L μ) (L μ')).V), M.actL (L μ') (L μ') (P.id (L μ'))
      (r₀ + (ψ.app (L μ')).f w₀)) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = _
    rw [M.id_actL]
  have hΘ : ((LeftModule.cone ψ).obj (L μ')).d
      ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) =
      ((LeftModule.coneIncl ψ).comp ψ'').unitImage - ψ'.unitImage := by
    rw [hu'', hu]
    change (GComplex.cone (ψ.app (L μ'))).d
      ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) = _
    rw [GComplex.cone_d_apply, hw₀, map_zero, add_zero]
    exact Prod.ext (zero_sub p₀).symm (add_sub_cancel_left r₀ _).symm
  have hΘdeg : ((w₀, 0) : (P.Hom (L μ) (L μ')).V × (M.obj (L μ')).V) ∈
      ((LeftModule.cone ψ).obj (L μ')).deg (a' - 1) b' := by
    refine ⟨?_, zero_mem _⟩
    change w₀ ∈ (P.Hom (L μ) (L μ')).deg (a' - 1 + 1 - a) (b' - b)
    rw [show a' - 1 + 1 - a = a' - a by ring]
    exact hw₀deg'
  refine ⟨ψ'', (LeftModule.coneSwap ψ ψ'').comp
    (LeftModule.coneHomotopy ψ' ((LeftModule.coneIncl ψ).comp ψ'') _ hΘ hΘdeg), fun c => ?_⟩
  exact GComplex.Hom.quasiIso_comp (LeftModule.coneHomotopy_quasiIso _ _ _ _ _ c)
    (LeftModule.coneSwap_quasiIso ψ ψ'' c)

/-- **Quantum insertion** (X 6988–6996). If `S → M → Q` is a triangle with `S` a shifted
simple of label `t` and `Q` quantum-sorted with factors `l'`, then `M` is quantum-sorted with
the exact multiset `t ::ₘ l'`. -/
theorem QuantumFiltration.insert (Q : P.QuantumSemiorthogonal L) (n : ℕ) :
    ∀ (l' : Multiset (ShiftLabel ι)), l'.card = n → ∀ (e : ℤ) (M : P.LeftModule)
      (t : ShiftLabel ι) (ψ : (shiftedSimple L t).Hom M),
      QuantumFiltration L l' e (LeftModule.cone ψ) →
      QuantumFiltration L (t ::ₘ l') (min t.2.2 e) M := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro l' hn e M t ψ F
  rcases F.cases with ⟨rfl, hac⟩ | ⟨t', l₁, ψ', rfl, he, F₁⟩
  · exact .mono (min_le_left _ _) (.step t ψ rfl (.zero hac))
  rcases le_or_gt t.2.2 t'.2.2 with hle | hlt
  · exact .mono (min_le_left _ _) (.step t ψ rfl (.mono hle (.step t' ψ' rfl F₁)))
  obtain ⟨ψ'', Φ, hΦ⟩ := quantum_exchange Q hlt ψ ψ'
  have F₂ := F₁.of_quasiIso Φ hΦ
  have F₃ := ih l₁.card (by rw [← hn, Multiset.card_cons]; omega) l₁ rfl t'.2.2
    (LeftModule.cone ψ'') t ((LeftModule.coneIncl ψ'').comp ψ) F₂
  rw [min_eq_right hlt.le] at F₃
  rw [Multiset.cons_swap]
  exact .mono ((min_le_right _ _).trans he) (.step t' ψ'' rfl F₃)

/-- **Full quantum-shift sorting** (X 6988–6996): under negative-quantum-degree vanishing,
every finite filtration by shifted simples can be sorted into nondecreasing quantum shift,
preserving the exact multiset `l` of factors. -/
theorem SimpleFiltration.sortQuantum (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) :
    ∃ e' : ℤ, QuantumFiltration L l e' M := by
  induction F with
  | zero h => exact ⟨0, .zero h⟩
  | step t ψ _ _ ih =>
    obtain ⟨e', F'⟩ := ih
    exact ⟨min t.2.2 e', F'.insert Q _ _ rfl e' _ t ψ⟩
  | mono _ _ ih => exact ih

/-- Full quantum-shift sorting with a prescribed lower bound on the quantum shifts. -/
theorem SimpleFiltration.sortQuantum_of_le (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e e₀ : ℤ} {M : P.LeftModule}
    (F : SimpleFiltration L false l e M) (hl : ∀ t ∈ l, e₀ ≤ t.2.2) :
    QuantumFiltration L l e₀ M := by
  obtain ⟨_, F'⟩ := F.sortQuantum Q
  exact F'.tighten hl

/-! ### Existence of the quantum triangle (X 6992–6994) -/

/-- Splitting a quantum-sorted filtration at any cutoff `a : ℤ` into a triangle
`B → M → cone u`, with quantum-sorted filtrations on both sides: shifts `≤ a` on `B` and
shifts `> a` on `cone u`. -/
theorem QuantumFiltration.exists_triangle {l : Multiset (ShiftLabel ι)} {e : ℤ}
    {M : P.LeftModule} (F : QuantumFiltration L l e M) (a : ℤ) :
    ∃ (B : P.LeftModule) (u : B.Hom M),
      QuantumFiltration L (l.filter (·.2.2 ≤ a)) e B ∧
      QuantumFiltration L (l.filter (fun t => a < t.2.2)) (a + 1) (LeftModule.cone u) := by
  induction F with
  | zero h =>
    refine ⟨LeftModule.zero P, LeftModule.zeroHom _, ?_, ?_⟩
    · simp only [Multiset.filter_zero]
      exact .zero (LeftModule.zero_acyclic P)
    · simp only [Multiset.filter_zero]
      exact .zero fun c => ((LeftModule.coneIncl (LeftModule.zeroHom _)).app c).acyclic_of_quasiIso
        (LeftModule.coneIncl_quasiIso_of_acyclic _ (LeftModule.zero_acyclic P) c) (h c)
  | @step e M l t ψ ht hQ ih =>
    by_cases hle : t.2.2 ≤ a
    · obtain ⟨B₁, u₁, FB₁, FC₁⟩ := ih
      refine ⟨LeftModule.conePullback ψ u₁, LeftModule.conePullbackMap ψ u₁, ?_, ?_⟩
      · rw [Multiset.filter_cons_of_pos (p := fun x : ShiftLabel ι => x.2.2 ≤ a) l hle]
        exact .step t (LeftModule.conePullbackIncl ψ u₁) ht
          (FB₁.of_quasiIso' (LeftModule.conePullbackProj ψ u₁)
            (LeftModule.conePullbackProj_quasiIso ψ u₁))
      · rw [Multiset.filter_cons_of_neg (p := fun x : ShiftLabel ι => a < x.2.2) l (not_lt.2 hle)]
        exact FC₁.of_quasiIso' (LeftModule.conePullbackCone ψ u₁)
          (LeftModule.conePullbackCone_quasiIso ψ u₁)
    · have hall : ∀ x ∈ t ::ₘ l, a < x.2.2 := fun x hx => by
        have hxge := (QuantumFiltration.step t ψ ht hQ).le_qshift x hx
        omega
      have hlow : (t ::ₘ l).filter (·.2.2 ≤ a) = 0 :=
        Multiset.filter_eq_nil.2 fun x hx => not_le.2 (hall x hx)
      have hhigh : (t ::ₘ l).filter (fun x => a < x.2.2) = t ::ₘ l :=
        Multiset.filter_eq_self.2 hall
      refine ⟨LeftModule.zero P, LeftModule.zeroHom M, ?_, ?_⟩
      · rw [hlow]
        exact .zero (LeftModule.zero_acyclic P)
      · rw [hhigh]
        exact (QuantumFiltration.mono (by omega : a + 1 ≤ e) (.step t ψ ht hQ)).of_quasiIso
          (LeftModule.coneIncl (LeftModule.zeroHom M))
          (LeftModule.coneIncl_quasiIso_of_acyclic _ (LeftModule.zero_acyclic P))
  | mono he _ ih =>
    obtain ⟨B, u, FB, FC⟩ := ih
    exact ⟨B, u, .mono he FB, FC⟩

/-- **Existence of the quantum triangle, quantum-sorted** (X 6992–6994). Given any finite
`SimpleFiltration` of `W` and any cutoff `a : ℤ`, under quantum semiorthogonality there exist
a left module `B` and a morphism `u : B → W` such that `B` has a quantum-sorted filtration
with factors `l.filter (·.2.2 ≤ a)` and `cone u` has a quantum-sorted filtration with factors
`l.filter (fun t => a < t.2.2)`. -/
theorem SimpleFiltration.exists_quantumTriangle_sorted (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) :
    ∃ (B : P.LeftModule) (u : B.Hom W) (eB : ℤ),
      QuantumFiltration L (l.filter (·.2.2 ≤ a)) eB B ∧
      QuantumFiltration L (l.filter (fun t => a < t.2.2)) (a + 1) (LeftModule.cone u) := by
  obtain ⟨e', FQ⟩ := F.sortQuantum Q
  obtain ⟨B, u, FB, FC⟩ := FQ.exists_triangle a
  exact ⟨B, u, e', FB, FC⟩

/-- **Existence of the quantum triangle** (Lemma X:11.4, X 6992–6994): "By semiorthogonality
we may therefore sort a finite expression into a triangle with the shifts `≤ a` first and
those `> a` last." Given any finite `SimpleFiltration L false l e W` and any cutoff `a : ℤ`,
under negative-quantum-degree vanishing there exist a left module `B` and `u : B.Hom W` such
that `B` is filtered by `l.filter (·.2.2 ≤ a)` and `LeftModule.cone u` is filtered by
`l.filter (fun t => a < t.2.2)`. -/
theorem SimpleFiltration.exists_quantumTriangle (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) :
    ∃ (B : P.LeftModule) (u : B.Hom W),
      SimpleFiltration L false (l.filter (·.2.2 ≤ a)) 0 B ∧
      SimpleFiltration L false (l.filter (fun t => a < t.2.2)) 0 (LeftModule.cone u) := by
  obtain ⟨B, u, _, FB, FC⟩ := F.exists_quantumTriangle_sorted Q a
  exact ⟨B, u, FB.toSimpleFiltration 0, FC.toSimpleFiltration 0⟩

/-- **Factorization through the bottom quantum layer**: any map `φ : L μ⟨h₀, q₀⟩ → W` with
`q₀ ≤ a` lifts up to homotopy along `u : B → W` whenever `cone u` is filtered by shifted
simples of quantum shifts strictly greater than `a`. -/
theorem SimpleFiltration.lift_shiftedSimple_of_le (Q : P.QuantumSemiorthogonal L)
    {B W : P.LeftModule} (u : B.Hom W) {lC : Multiset (ShiftLabel ι)} {eC a : ℤ}
    (FC : SimpleFiltration L false lC eC (LeftModule.cone u))
    (hlC : ∀ t ∈ lC, a < t.2.2) {t : ShiftLabel ι} (ht : t.2.2 ≤ a)
    (φ : (shiftedSimple L t).Hom W) :
    ∃ φ' : (shiftedSimple L t).Hom B,
      ∀ c ξ, ((u.comp φ').app c).mapH ξ = (φ.app c).mapH ξ := by
  have hbot : ((LeftModule.cone u).obj (L t.1)).Hdeg t.2.1 t.2.2 = ⊥ :=
    FC.Hdeg_eq_bot_of_q_lt Q t.1 fun x hx => lt_of_le_of_lt ht (hlC x hx)
  let ψ := (LeftModule.coneIncl u).comp φ
  have hcl : ((LeftModule.cone u).obj (L t.1)).d ψ.unitImage = 0 := ψ.unitImage_closed
  have hmem : ψ.unitImage ∈ ((LeftModule.cone u).obj (L t.1)).deg t.2.1 t.2.2 := ψ.unitImage_mem
  have hz : ((LeftModule.cone u).obj (L t.1)).cls ψ.unitImage hcl = 0 := by
    have hm := ((LeftModule.cone u).obj (L t.1)).cls_mem_Hdeg hcl hmem
    rw [hbot] at hm
    exact (Submodule.mem_bot k).1 hm
  obtain ⟨bw₀, hbw₀⟩ := (((LeftModule.cone u).obj (L t.1)).cls_eq_zero_iff_exists _ hcl).1 hz
  obtain ⟨bw, hbwdeg, hbw⟩ :=
    ((LeftModule.cone u).obj (L t.1)).exists_primitive_of_mem_deg hmem bw₀ hbw₀
  obtain ⟨b, w⟩ : (B.obj (L t.1)).V × (W.obj (L t.1)).V := bw
  have hbw' : (GComplex.cone (u.app (L t.1))).d ((b, w) : (B.obj (L t.1)).V × (W.obj (L t.1)).V) =
      ((0, φ.unitImage) : (B.obj (L t.1)).V × (W.obj (L t.1)).V) := hbw
  rw [GComplex.cone_d_apply] at hbw'
  have hb : (B.obj (L t.1)).d b = 0 := neg_eq_zero.mp (congrArg Prod.fst hbw')
  have hw : (u.app (L t.1)).f b + (W.obj (L t.1)).d w = φ.unitImage := congrArg Prod.snd hbw'
  have hbdeg : b ∈ (B.obj (L t.1)).deg t.2.1 t.2.2 := by
    have h1 : b ∈ (B.obj (L t.1)).deg (t.2.1 - 1 + 1) t.2.2 := hbwdeg.1
    rwa [sub_add_cancel] at h1
  let φ' : (shiftedSimple L t).Hom B := B.ofShiftedElement (L t.1) t.2.1 t.2.2 b hb hbdeg
  refine ⟨φ', fun c ξ => ?_⟩
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  have hf' : (P.Hom (L t.1) c).d f = 0 := hf
  have hsf : (P.Hom (L t.1) c).d ((P.Hom (L t.1) c).sgn f) = 0 := by
    rw [GComplex.d_sgn, hf', map_zero, neg_zero]
  refine GComplex.cls_eq_of_sub_eq_d _ _ _
    (-W.actL (L t.1) c ((P.Hom (L t.1) c).sgn f) w) ?_
  rw [map_neg, W.d_actL, hsf, map_zero, LinearMap.zero_apply, zero_add, GComplex.sgn_sgn]
  have hu' : ((u.comp φ').app c).f f = W.actL (L t.1) c f ((u.app (L t.1)).f b) := by
    change (u.app c).f (B.actL (L t.1) c f b) = _
    rw [u.app_actL]
  have hφ : (φ.app c).f f = W.actL (L t.1) c f φ.unitImage := φ.app_shiftedYoneda c f
  rw [hu', hφ, ← hw, map_add]
  abel

/-! ### Unconditional bottom quantum layer and `BottomLayer` wiring (X 6997–7001, 7058–7060) -/

/-- **Unconditional bottom quantum layer** (Lemma X:11.4, X 6988–7001). Given any finite
`SimpleFiltration L false l e W`, `SimpleLabels L`, negative-quantum-degree vanishing, and
`(W.obj (L ν)).CohGE 0` for all `ν`, at any cutoff `a : ℤ` there exist a bottom quantum layer
`B` and a morphism `u : B.Hom W` such that:
1. `B` is filtered by `l.filter (·.2.2 ≤ a)`;
2. `LeftModule.cone u` is filtered by `l.filter (fun t => a < t.2.2)`;
3. `B` inherits `(B.obj (L ν)).CohGE 0` for all `ν`;
4. `u` is injective on `δ = 0` cohomology at every simple `L ν`. -/
theorem SimpleFiltration.exists_bottomQuantumLayer (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) (hW : ∀ ν, (W.obj (L ν)).CohGE 0) :
    ∃ (B : P.LeftModule) (u : B.Hom W),
      SimpleFiltration L false (l.filter (·.2.2 ≤ a)) 0 B ∧
      SimpleFiltration L false (l.filter (fun t => a < t.2.2)) 0 (LeftModule.cone u) ∧
      (∀ ν, (B.obj (L ν)).CohGE 0) ∧
      (∀ ν, ∀ ξ ∈ (B.obj (L ν)).Hδ 0, (u.app (L ν)).mapH ξ = 0 → ξ = 0) := by
  obtain ⟨B, u, FB, FC⟩ := F.exists_quantumTriangle Q a
  have hB := SimpleFiltration.layer_cohGE S u (fun b => b ≤ a) FB
    (fun t ht => (Multiset.mem_filter.1 ht).2) FC
    (fun t ht => not_le.2 (Multiset.mem_filter.1 ht).2) hW
  have hinj : ∀ ν, ∀ ξ ∈ (B.obj (L ν)).Hδ 0, (u.app (L ν)).mapH ξ = 0 → ξ = 0 :=
    fun ν _ hξ h0 => SimpleFiltration.layer_injective S u (fun b => b ≤ a) FB
      (fun t ht => (Multiset.mem_filter.1 ht).2) FC
      (fun t ht => not_le.2 (Multiset.mem_filter.1 ht).2) hW ν hξ h0
  exact ⟨B, u, FB, FC, hB, hinj⟩

/-- Specialization of `SimpleFiltration.exists_bottomQuantumLayer` to a minimum quantum shift
`q` (such as `q = -d` in Lemma X:11.4): the bottom layer is filtered by `l.filter (·.2.2 = q)`
and the upper layers by `l.filter (fun t => q < t.2.2)`. -/
theorem SimpleFiltration.exists_minQuantumLayer (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {l : Multiset (ShiftLabel ι)} {e q : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (hmin : ∀ t ∈ l, q ≤ t.2.2)
    (hW : ∀ ν, (W.obj (L ν)).CohGE 0) :
    ∃ (B : P.LeftModule) (u : B.Hom W),
      SimpleFiltration L false (l.filter (·.2.2 = q)) 0 B ∧
      SimpleFiltration L false (l.filter (fun t => q < t.2.2)) 0 (LeftModule.cone u) ∧
      (∀ ν, (B.obj (L ν)).CohGE 0) ∧
      (∀ ν, ∀ ξ ∈ (B.obj (L ν)).Hδ 0, (u.app (L ν)).mapH ξ = 0 → ξ = 0) := by
  obtain ⟨B, u, FB, FC, hB, hinj⟩ := F.exists_bottomQuantumLayer S Q q hW
  have heq : l.filter (·.2.2 ≤ q) = l.filter (·.2.2 = q) :=
    Multiset.filter_congr fun t ht =>
      ⟨fun hle => le_antisymm hle (hmin t ht), fun he => he.le⟩
  rw [heq] at FB
  exact ⟨B, u, FB, FC, hB, hinj⟩

/-- The canonical bottom quantum layer at cutoff `a` extracted from `exists_quantumTriangle`. -/
def SimpleFiltration.quantumLayer (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) : P.LeftModule :=
  (F.exists_quantumTriangle Q a).choose

/-- The inclusion of the canonical bottom quantum layer `F.quantumLayer Q a` into `W`. -/
def SimpleFiltration.quantumLayerIncl (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) : (F.quantumLayer Q a).Hom W :=
  (F.exists_quantumTriangle Q a).choose_spec.choose

theorem SimpleFiltration.quantumLayer_filtration (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) :
    SimpleFiltration L false (l.filter (·.2.2 ≤ a)) 0 (F.quantumLayer Q a) :=
  (F.exists_quantumTriangle Q a).choose_spec.choose_spec.1

theorem SimpleFiltration.quantumLayer_upperFiltration (Q : P.QuantumSemiorthogonal L)
    {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) :
    SimpleFiltration L false (l.filter (fun t => a < t.2.2)) 0
      (LeftModule.cone (F.quantumLayerIncl Q a)) :=
  (F.exists_quantumTriangle Q a).choose_spec.choose_spec.2

theorem SimpleFiltration.quantumLayer_cohGE (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) (hW : ∀ ν, (W.obj (L ν)).CohGE 0) (ν : ι) :
    ((F.quantumLayer Q a).obj (L ν)).CohGE 0 :=
  SimpleFiltration.layer_cohGE S (F.quantumLayerIncl Q a) (fun b => b ≤ a)
    (F.quantumLayer_filtration Q a) (fun _ ht => (Multiset.mem_filter.1 ht).2)
    (F.quantumLayer_upperFiltration Q a) (fun _ ht => not_le.2 (Multiset.mem_filter.1 ht).2) hW ν

theorem SimpleFiltration.quantumLayer_injective (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {l : Multiset (ShiftLabel ι)} {e : ℤ} {W : P.LeftModule}
    (F : SimpleFiltration L false l e W) (a : ℤ) (hW : ∀ ν, (W.obj (L ν)).CohGE 0) (ν : ι)
    {ξ : ((F.quantumLayer Q a).obj (L ν)).H} (hξ : ξ ∈ ((F.quantumLayer Q a).obj (L ν)).Hδ 0)
    (h0 : ((F.quantumLayerIncl Q a).app (L ν)).mapH ξ = 0) : ξ = 0 :=
  SimpleFiltration.layer_injective S (F.quantumLayerIncl Q a) (fun b => b ≤ a)
    (F.quantumLayer_filtration Q a) (fun _ ht => (Multiset.mem_filter.1 ht).2)
    (F.quantumLayer_upperFiltration Q a) (fun _ ht => not_le.2 (Multiset.mem_filter.1 ht).2)
    hW ν hξ h0

/-- Direct constructor of `BottomLayer L Y X q` from any quantum triangle `B → yoneda X` at
minimum quantum shift `q` together with a `δ = 0`-injective socle map `yoneda Y → B`. -/
def BottomLayer.ofQuantumTriangle {Y X : P.Obj} {l : Multiset (ShiftLabel ι)} {eB eC q : ℤ}
    (B : P.LeftModule) (u : B.Hom (P.yoneda X))
    (FB : SimpleFiltration L false (l.filter (·.2.2 ≤ q)) eB B)
    (FC : SimpleFiltration L false (l.filter (fun t => q < t.2.2)) eC (LeftModule.cone u))
    (hmin : ∀ t ∈ l, q ≤ t.2.2) (socle : (P.yoneda Y).Hom B)
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    BottomLayer L Y X q where
  layer := B
  incl := u
  socle := socle
  layerFactors := l.filter (·.2.2 ≤ q)
  layer_filtration := ⟨eB, FB⟩
  layer_shift := fun t ht =>
    le_antisymm (Multiset.mem_filter.1 ht).2 (hmin t (Multiset.mem_filter.1 ht).1)
  upperFactors := l.filter (fun t => q < t.2.2)
  upper_filtration := ⟨eC, FC⟩
  upper_shift := fun _ ht => (Multiset.mem_filter.1 ht).2
  socle_injective := hsocle

/-- **Direct constructor of `BottomLayer L Y X q` from a finite filtration of `X`**
(Lemma X:11.4, X 6988–7001, 7058–7060). Given negative-quantum-degree vanishing, any finite
`SimpleFiltration` of `P.yoneda X` whose factors have quantum shift at least `q`, and a
`δ = 0`-injective socle map `P.yoneda Y → F.quantumLayer Q q`, this builds `BottomLayer L Y X q`
without assuming the existence of the quantum triangle as a separate hypothesis. -/
def BottomLayer.ofFiltration (Q : P.QuantumSemiorthogonal L) {Y X : P.Obj}
    {l : Multiset (ShiftLabel ι)} {e q : ℤ} (F : SimpleFiltration L false l e (P.yoneda X))
    (hmin : ∀ t ∈ l, q ≤ t.2.2) (socle : (P.yoneda Y).Hom (F.quantumLayer Q q))
    (hsocle : ∀ μ, ∀ ξ ∈ (P.Hom Y (L μ)).Hδ 0, (socle.app (L μ)).mapH ξ = 0 → ξ = 0) :
    BottomLayer L Y X q :=
  BottomLayer.ofQuantumTriangle (F.quantumLayer Q q) (F.quantumLayerIncl Q q)
    (F.quantumLayer_filtration Q q) (F.quantumLayer_upperFiltration Q q) hmin socle hsocle

/-- For a simple source `Y = L μ` at minimum quantum shift `0`, any closed map `p : X → L μ`
of bidegree `(0, 0)` with nonzero cohomology class lifts unconditionally to the bottom quantum
layer, producing a `BottomLayer L (L μ) X 0` whose composite projection agrees with `p` on
cohomology. -/
theorem SimpleFiltration.exists_bottomLayer_of_simple (S : P.SimpleLabels L)
    (Q : P.QuantumSemiorthogonal L) {X : P.Obj} {μ : ι} {l : Multiset (ShiftLabel ι)} {e : ℤ}
    (F : SimpleFiltration L false l e (P.yoneda X)) (hmin : ∀ t ∈ l, 0 ≤ t.2.2)
    (p : (P.Hom X (L μ)).V) (hp : (P.Hom X (L μ)).d p = 0) (hpdeg : p ∈ (P.Hom X (L μ)).deg 0 0)
    (hne : (P.Hom X (L μ)).cls p hp ≠ 0) :
    ∃ D : BottomLayer L (L μ) X 0,
      ∀ c ξ, (((P.yoneda X).ofElement (L μ) D.proj D.proj_closed D.proj_deg).app c).mapH ξ =
        (((P.yoneda X).ofElement (L μ) p hp hpdeg).app c).mapH ξ := by
  let φ : (shiftedSimple L (μ, 0, 0)).Hom (P.yoneda X) :=
    (P.yoneda X).ofShiftedElement (L μ) 0 0 p hp hpdeg
  obtain ⟨φ', hφ'⟩ := SimpleFiltration.lift_shiftedSimple_of_le Q (F.quantumLayerIncl Q 0)
    (F.quantumLayer_upperFiltration Q 0) (fun t ht => (Multiset.mem_filter.1 ht).2)
    (show ((μ, 0, 0) : ShiftLabel ι).2.2 ≤ 0 from le_rfl) φ
  let b : ((F.quantumLayer Q 0).obj (L μ)).V := φ'.unitImage
  have hb : ((F.quantumLayer Q 0).obj (L μ)).d b = 0 := φ'.unitImage_closed
  have hbdeg : b ∈ ((F.quantumLayer Q 0).obj (L μ)).deg 0 0 := φ'.unitImage_mem
  let socle : (P.yoneda (L μ)).Hom (F.quantumLayer Q 0) :=
    (F.quantumLayer Q 0).ofElement (L μ) b hb hbdeg
  have hcomp : ∀ c ξ, (((F.quantumLayerIncl Q 0).comp socle).app c).mapH ξ =
      (((P.yoneda X).ofElement (L μ) p hp hpdeg).app c).mapH ξ := by
    intro c ξ
    obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
    have h1 : (((F.quantumLayerIncl Q 0).comp socle).app c).f f =
        (((F.quantumLayerIncl Q 0).comp φ').app c).f f := by
      change ((F.quantumLayerIncl Q 0).app c).f
          ((F.quantumLayer Q 0).actL (L μ) c f φ'.unitImage) =
        ((F.quantumLayerIncl Q 0).app c).f ((φ'.app c).f f)
      rw [φ'.app_shiftedYoneda]
    have h2 : (((P.yoneda X).ofElement (L μ) p hp hpdeg).app c).f f = (φ.app c).f f := rfl
    have hcls1 : (((F.quantumLayerIncl Q 0).comp socle).app c).mapH
        ((P.Hom (L μ) c).cls f hf) =
        (((F.quantumLayerIncl Q 0).comp φ').app c).mapH
          (((shiftedSimple L (μ, 0, 0)).obj c).cls f hf) := by
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      exact GComplex.cls_congr _ _ _ h1
    have hcls2 : (φ.app c).mapH (((shiftedSimple L (μ, 0, 0)).obj c).cls f hf) =
        (((P.yoneda X).ofElement (L μ) p hp hpdeg).app c).mapH
          ((P.Hom (L μ) c).cls f hf) := by
      rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
      exact GComplex.cls_congr _ _ _ h2.symm
    exact hcls1.trans ((hφ' c _).trans hcls2)
  have hsocle : ∀ ν, ∀ ξ ∈ (P.Hom (L μ) (L ν)).Hδ 0, (socle.app (L ν)).mapH ξ = 0 → ξ = 0 := by
    intro ν ξ hξ h0
    by_cases hμν : μ = ν
    · subst hμν
      obtain ⟨c, rfl⟩ := S.exists_smul_id μ hξ
      have hmap : (((F.quantumLayerIncl Q 0).comp socle).app (L μ)).mapH
          (c • (P.Hom (L μ) (L μ)).cls (P.id (L μ)) (P.id_closed (L μ))) = 0 := by
        rw [show (((F.quantumLayerIncl Q 0).comp socle).app (L μ)).mapH _ =
          ((F.quantumLayerIncl Q 0).app (L μ)).mapH ((socle.app (L μ)).mapH _) from
            GComplex.Hom.mapH_comp _ _ _, h0, map_zero]
      rw [hcomp (L μ), map_smul] at hmap
      have hid : (((P.yoneda X).ofElement (L μ) p hp hpdeg).app (L μ)).mapH
          ((P.Hom (L μ) (L μ)).cls (P.id (L μ)) (P.id_closed (L μ))) =
          (P.Hom X (L μ)).cls p hp := by
        rw [GComplex.Hom.mapH_cls]
        exact GComplex.cls_congr _ _ _ ((P.yoneda X).id_actL (L μ) p)
      rw [hid] at hmap
      rcases smul_eq_zero.mp hmap with hc | hc
      · rw [hc, zero_smul]
      · exact absurd hc hne
    · rw [S.Hδ_zero_eq_bot hμν, Submodule.mem_bot] at hξ
      exact hξ
  let D := BottomLayer.ofFiltration Q F hmin socle hsocle
  refine ⟨D, fun c ξ => ?_⟩
  rw [← hcomp c ξ]
  obtain ⟨f, hf, rfl⟩ := GComplex.exists_cls ξ
  rw [GComplex.Hom.mapH_cls, GComplex.Hom.mapH_cls]
  exact GComplex.cls_congr _ _ _ (D.ofElement_proj c f)

end QuantumSorting

end DGCat

end ExoticS4
