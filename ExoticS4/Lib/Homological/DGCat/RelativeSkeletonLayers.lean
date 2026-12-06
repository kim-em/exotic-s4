module

public import ExoticS4.Lib.Homological.DGCat.RelativeSkeleta
public import ExoticS4.Lib.Homological.DeformationRetract

/-!
# Layers of the relative skeleta

For the fiber of a map to a remainder, the next relative counit introduces
one tested induced term. The comparison is a deformation retract of the
adjacent stage cone (X l.6424–6449, 8148–8152).
-/

@[expose] public noncomputable section

namespace ExoticS4.GComplex

variable {k : Type} [Field k] {A B I : GComplex k}

/-- The differential of the fiber of the original cone inclusion. -/
theorem fiberConeIncl_d (u : Hom I B) (a : B.V) (c : I.V) (b : B.V) :
    (fiber (coneIncl u)).d (a, c, b) = (B.d a, I.d c, -(a + (u.f c + B.d b))) := by
  rw [fiber_d_apply, cone_d_apply]
  change _ = (_ : B.V × I.V × B.V)
  simp only [coneIncl, LinearMap.inr_apply, Prod.mk_add_mk, Prod.neg_mk, zero_add, neg_neg]

/-- The differential of the adjacent-fiber cone in the two test coordinates. -/
theorem fiberStep_d (f : Hom A B) (u : Hom I B)
    (a : A.V) (b : B.V) (a' : A.V) (c : I.V) (b' : B.V) :
    (cone (fiberMap f ((coneIncl u).comp f) (coneIncl u) (fun _ => rfl))).d
      ((a, b), a', c, b') =
    ((-A.d a, f.f a + B.d b), a + A.d a', I.d c, b + -(f.f a' + (u.f c + B.d b'))) := by
  let g := (coneIncl u).comp f
  let w := fiberMap f g (coneIncl u) (fun _ => rfl)
  have h := cone_d_apply w ((a, b) : (fiber f).V) ((a', c, b') : (fiber g).V)
  refine h.trans ?_
  have hw : w.f (a, b) = (a, 0, b) := rfl
  erw [hw, fiber_d_apply f a b, fiber_d_apply g a' (c, b'), cone_d_apply u c b']
  change ((-(A.d a, -(f.f a + B.d b)) : A.V × B.V),
    ((a, 0, b) : A.V × I.V × B.V) +
      (A.d a', -((0, f.f a') + (-I.d c, u.f c + B.d b')))) = _
  simp only [Prod.mk_add_mk, Prod.neg_mk, zero_add, neg_neg]
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext (zero_add _) rfl))

/-- The fiber of the inclusion into a counit cone has the original induced
term as its retract (X l.6448–6451). The embedding projects to `u`. -/
def fiberConeInclRetract (u : Hom I B) : DeformationRetract (fiber (coneIncl u)) I := by
  let P := fiber (coneIncl u)
  let project : Hom P I :=
    { f := -(LinearMap.fst k I.V B.V ∘ₗ LinearMap.snd k B.V (I.V × B.V))
      comm := LinearMap.ext fun ⟨a, c, b⟩ => by
        change -((P.d (a, c, b)).2.1) = I.d (-c)
        rw [fiberConeIncl_d, map_neg]
      deg_le := by
        intro h q x hx
        have hc := ((mem_cone_deg u).mp ((mem_cone_deg (coneIncl u)).mp hx).2).1
        change -x.2.1 ∈ I.deg h q
        exact neg_mem (by simpa only [sub_add_cancel] using hc) }
  let embed : Hom I P :=
    { f := u.f.prod ((-LinearMap.id).prod (0 : I.V →ₗ[k] B.V))
      comm := LinearMap.ext fun x => by
        change (u.f (I.d x), -I.d x, 0) = P.d (u.f x, -x, 0)
        rw [fiberConeIncl_d, map_neg, map_neg, map_zero, add_zero, add_neg_cancel, neg_zero,
          ← u.comm_apply]
      deg_le := by
        intro h q x hx
        apply (mem_cone_deg (coneIncl u)).mpr
        refine ⟨?_, (mem_cone_deg u).mpr ⟨?_, ?_⟩⟩
        · simpa only [sub_add_cancel] using u.map_mem_deg hx
        · change -x ∈ I.deg (h - 1 + 1) q
          exact neg_mem (by simpa only [sub_add_cancel] using hx)
        · exact zero_mem _ }
  refine ⟨project, embed, ?_, ?_, ?_, ?_⟩
  · exact (-(LinearMap.snd k I.V B.V ∘ₗ LinearMap.snd k B.V (I.V × B.V))).prod 0
  · intro h q x hx
    refine (mem_cone_deg (coneIncl u)).mpr ⟨?_, zero_mem _⟩
    change -x.2.2 ∈ B.deg (h - 1 - 1 + 1) q
    exact neg_mem (by
      simpa only [sub_add_cancel] using
        ((mem_cone_deg u).mp ((mem_cone_deg (coneIncl u)).mp hx).2).2)
  · intro x
    exact neg_neg x
  · rintro ⟨a, c, b⟩
    change (fun x y : P.V => x + y) (P.d (-b, 0, 0)) (-(P.d (a, c, b)).2.2, 0, 0) =
      (fun x y : P.V => x - y) (a, c, b) (u.f (-c), -(-c), 0)
    erw [fiberConeIncl_d, fiberConeIncl_d]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change B.d (-b) + -(-(a + (u.f c + B.d b))) = a - u.f (-c)
      rw [neg_neg, map_neg, map_neg]
      abel
    · change I.d 0 + 0 = c - -(-c)
      simp
    · change -(-b + (u.f 0 + B.d 0)) + 0 = b - 0
      simp

/-- The cone between two adjacent fibers retracts onto the tested induced term
of the next counit (X l.6424–6449). -/
def fiberStepRetract (f : Hom A B) (u : Hom I B) :
    DeformationRetract
      (cone (fiberMap f ((coneIncl u).comp f) (coneIncl u) (fun _ => rfl))) I := by
  let g := (coneIncl u).comp f
  let w := fiberMap f g (coneIncl u) (fun _ => rfl)
  let P := cone w
  let project : Hom P I :=
    { f := LinearMap.fst k I.V B.V ∘ₗ LinearMap.snd k A.V (I.V × B.V) ∘ₗ
        LinearMap.snd k (A.V × B.V) (A.V × (I.V × B.V))
      comm := LinearMap.ext fun ⟨⟨a, b⟩, a', c, b'⟩ => by
        change (P.d ((a, b), a', c, b')).2.2.1 = I.d c
        rw [show P.d ((a, b), a', c, b') = _ from fiberStep_d f u a b a' c b']
      deg_le := by
        intro h q x hx
        have hy := ((mem_cone_deg w).mp hx).2
        have hc := ((mem_cone_deg u).mp ((mem_cone_deg g).mp hy).2).1
        change x.2.2.1 ∈ I.deg h q
        simpa only [sub_add_cancel] using hc }
  let embed : Hom I P :=
    { f := (LinearMap.prod 0 u.f).prod (LinearMap.prod 0 (LinearMap.prod LinearMap.id 0))
      comm := LinearMap.ext fun x => by
        change ((0, u.f (I.d x)), 0, I.d x, 0) = P.d ((0, u.f x), 0, x, 0)
        rw [show P.d ((0, u.f x), 0, x, 0) = _ from fiberStep_d f u 0 (u.f x) 0 x 0]
        simp [← u.comm_apply]
      deg_le := by
        intro h q x hx
        apply (mem_cone_deg w).mpr
        refine ⟨(mem_cone_deg f).mpr ⟨zero_mem _, ?_⟩,
          (mem_cone_deg g).mpr ⟨zero_mem _, (mem_cone_deg u).mpr ⟨?_, zero_mem _⟩⟩⟩
        · simpa only [add_sub_cancel_right] using u.map_mem_deg hx
        · change x ∈ I.deg (h - 1 + 1) q
          simpa only [sub_add_cancel] using hx }
  refine ⟨project, embed, ?_, ?_, ?_, ?_⟩
  · let y := LinearMap.snd k (A.V × B.V) (A.V × (I.V × B.V))
    exact (((LinearMap.fst k A.V (I.V × B.V)).prod
      (LinearMap.snd k I.V B.V ∘ₗ LinearMap.snd k A.V (I.V × B.V))).comp y).prod 0
  · intro h q x hx
    have hy := ((mem_cone_deg w).mp hx).2
    obtain ⟨ha, hh⟩ := (mem_cone_deg g).mp hy
    have hb := ((mem_cone_deg u).mp hh).2
    refine (mem_cone_deg w).mpr ⟨(mem_cone_deg f).mpr ⟨?_, ?_⟩, zero_mem _⟩
    · change x.2.1 ∈ A.deg (h - 1 + 1 - 1 + 1) q
      simpa only [sub_add_cancel] using ha
    · change x.2.2.2 ∈ B.deg (h - 1 + 1 - 1) q
      simpa only [sub_add_cancel] using hb
  · intro x
    rfl
  · rintro ⟨⟨a, b⟩, a', c, b'⟩
    change (fun x y : P.V => x + y) (P.d ((a', b'), 0, 0, 0))
      (((P.d ((a, b), a', c, b')).2.1, (P.d ((a, b), a', c, b')).2.2.2), 0, 0, 0) =
      (fun x y : P.V => x - y) ((a, b), a', c, b') ((0, u.f c), 0, c, 0)
    rw [show P.d ((a', b'), 0, 0, 0) = _ from fiberStep_d f u a' b' 0 0 0,
      show P.d ((a, b), a', c, b') = _ from fiberStep_d f u a b a' c b']
    change (((-A.d a', f.f a' + B.d b'), a' + A.d 0, I.d 0,
      b' + -(f.f 0 + (u.f 0 + B.d 0))) : (A.V × B.V) × (A.V × I.V × B.V)) +
      ((a + A.d a', b + -(f.f a' + (u.f c + B.d b'))), 0, 0, 0) =
      ((a, b), a', c, b') - ((0, u.f c), 0, c, 0)
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change -A.d a' + (a + A.d a') = a - 0
      abel
    · change f.f a' + B.d b' + (b + -(f.f a' + (u.f c + B.d b'))) = b - u.f c
      abel
    · change a' + A.d 0 + 0 = a' - 0
      simp
    · change I.d 0 + 0 = c - c
      simp
    · change b' + -(f.f 0 + (u.f 0 + B.d 0)) + 0 = b' - 0
      simp

/-- The same retract computation applies after comparing the specified remainder with
its tested cone model (X l.6424–6449). -/
theorem fiberStep_layer {B' : GComplex k} (f : Hom A B) (g : Hom A B') (u : Hom I B)
    (v : Hom (cone u) B') (m : Hom B B') (hm : ∀ b, v.f (0, b) = m.f b)
    (hg : ∀ a, m.f (f.f a) = g.f a) (hv : Function.Bijective v.f) :
    QuasiIsomorphic I (cone (fiberMap f g m hg)) := by
  let leftStep := fiberMap f ((coneIncl u).comp f) (coneIncl u) (fun _ => rfl)
  let rightStep := fiberMap f g m hg
  let bridge := fiberMap ((coneIncl u).comp f) g v (fun a => (hm (f.f a)).trans (hg a))
  have h : ∀ a, bridge.f (leftStep.f a) = rightStep.f ((Hom.id _).f a) := by
    rintro ⟨a, b⟩
    exact Prod.ext rfl (hm b)
  let r := fiberStepRetract f u
  have hbridge : bridge.QuasiIso := bridge.quasiIso_of_bijective
    (Function.Bijective.prodMap Function.bijective_id hv)
  exact ⟨_, r.project, coneComparison leftStep rightStep (Hom.id _) bridge h,
    r.project_quasiIso, coneComparison_quasiIso _ _ _ _ h
      ((Hom.id _).quasiIso_of_bijective Function.bijective_id) hbridge⟩

end ExoticS4.GComplex

namespace ExoticS4.DGCat

open GComplex

variable {k : Type} [Field k] {C D : DGCat k}
variable (F : DGFunctor C D) (M : D.RightModule) (L : D.LeftModule)

/-- The induced term at a stage of the normalized relative counit tower
(X l.6424–6449, 8148–8152). -/
abbrev DGFunctor.relativeTestedInduction (n : ℕ) :=
  barTensor M (F.induceLeft (F.restrictLeft (F.relativeRemainder L n)))

private theorem DGFunctor.relativeStep_coneIncl (n : ℕ) (x : (F.relativeTestedRemainder M L n).V) :
    (leftBarCone M (F.relativeAug (F.relativeRemainder L n))).f (0, x) =
      (barMap M (F.relativeRemainderStep L n)).f x := by
  change barConeJ M _ 0 + barConeI M _ x = _
  rw [map_zero, zero_add]
  rfl

/-- The stage at length zero is the actual restricted scalar tensor, in its
induced form (X l.6424–6429, 6448–6451). -/
theorem DGFunctor.relativeSkeleton_zero :
    GComplex.QuasiIsomorphic (F.relativeTestedInduction M L 0) (F.relativeSkeleton M L 0) := by
  let u := barMap M (F.relativeAug L)
  let v := leftBarCone M (F.relativeAug L)
  let r := fiberConeInclRetract u
  let f := fiberMap (coneIncl u) (F.relativeToTestedRemainder M L 1) v
    (fun x => F.relativeStep_coneIncl M L 0 x)
  refine ⟨_, r.project, f, r.project_quasiIso, f.quasiIso_of_bijective ?_⟩
  exact Function.Bijective.prodMap Function.bijective_id (leftBarCone_bijective M (F.relativeAug L))

/-- Every transition cone is the corresponding tested induced term of the
normalized remainder. This comparison applies at arbitrary stage number
(X l.6424–6449, 8148–8152). -/
theorem DGFunctor.relativeSkeleton_layer (n : ℕ) :
    GComplex.QuasiIsomorphic (F.relativeTestedInduction M L (n + 1))
      (cone (F.relativeSkeletonNext M L n)) := by
  let φ := F.relativeAug (F.relativeRemainder L (n + 1))
  exact fiberStep_layer (F.relativeToTestedRemainder M L (n + 1))
    (F.relativeToTestedRemainder M L (n + 2)) (barMap M φ) (leftBarCone M φ)
    (barMap M (F.relativeRemainderStep L (n + 1))) (F.relativeStep_coneIncl M L (n + 1))
    (fun _ => rfl) (leftBarCone_bijective M φ)

end ExoticS4.DGCat
