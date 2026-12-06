import ExoticS4.Lib.Gluing.MarkedExcision
import ExoticS4.Lib.Homological.DGCat.RelativeBarCounit
import ExoticS4.Lib.Homological.GComplexInverse
import ExoticS4.Paper.PlanarHom.GradedTransfer

/-!
# Marked comparison of appended Hom bars

The separating-cut formula uses the actual lifted tangle readings for both
objects and keeps the two appended bank coefficients and their actions. The
bank coefficients may themselves be presented by disk cuts, provided the
comparisons are maps of modules over the page-band category. This is the
compatibility needed to transport the bound in X l.2675–2687 through the
bar for F l.254–266.
-/

namespace ExoticS4.MarkedExcision

open DGCat Strict
open scoped TensorProduct

variable {k : Type} [Field k] {X : ClosedSmooth4} {cut : Cut X}
  {o : X.Orientation} {T : ThomModel} {S : cut.Seam}
  {F : FaceTheory k o cut T} {C : S.ProductCollar}

/-- A collared presentation of an actual tangle. The source and target can
already contain the peripheral diagrams. The profile and both bank tangles
retain their prescribed lifts (F l.245–250, 254–266). -/
structure HomReading (E : MarkedExcision F C) (t : F.Link) where
  /-- The actual lifted endpoint configuration on the joining band. -/
  profile : E.bands.Conf
  /-- The tangle and full lift on the negative bank. -/
  negative : S.PieceTangle .neg (E.profile profile)
  /-- The tangle and full lift on the positive bank. -/
  positive : S.PieceTangle .pos (E.profile profile)
  /-- The agreement with the full tangle on both banks and on the joining collar. -/
  reading : C.Reading t (E.profile profile) negative positive

namespace HomReading

variable {E : MarkedExcision F C} {a b : F.Link}
  (x : HomReading E a) (y : HomReading E b)

/-- The two bank objects at the actual lifted profile (F l.254–259). -/
def obj : (E.bands.relTensor E.negative E.positive).Obj :=
  ⟨x.profile, E.negObj _ x.negative, E.posObj _ x.positive⟩

/-- The glued object marking (F l.245–247, 254–262). -/
theorem compare_obj : E.compare.obj x.obj = F.obj a :=
  E.compare_obj _ _ _ _ x.reading

/-- The contravariant coefficient `Hom(xa,x')` in F (1.1), l.258–261.
The right action uses the same band appending as the objects. -/
noncomputable abbrev right : (E.bands.Cat x.profile y.profile).RightModule :=
  E.negative.homModule x.obj.2.1 y.obj.2.1

/-- The covariant coefficient `Hom(y,ay')` in F (1.1), l.258–261. -/
noncomputable abbrev left : (E.bands.Cat x.profile y.profile).LeftModule :=
  E.positive.homModule x.obj.2.2 y.obj.2.2

/-- The marked Hom comparison for a separating cut, with the appended Hom
coefficients in every layer of the bar (F l.254–266). -/
noncomputable def compareHom : GComplex.Hom (barTensor (x.right y) (x.left y))
    (F.C.Hom (F.obj a) (F.obj b)) :=
  (F.C.castHom x.compare_obj y.compare_obj).comp (E.compare.map x.obj y.obj)

private theorem comp_quasiIso {P Q R : GComplex k} (g : GComplex.Hom Q R)
    (f : GComplex.Hom P Q) (hg : g.QuasiIso) (hf : f.QuasiIso) : (g.comp f).QuasiIso := by
  have h : (g.comp f).mapH = g.mapH ∘ₗ f.mapH := LinearMap.ext (g.mapH_comp f)
  rw [GComplex.Hom.QuasiIso, h]
  exact hg.comp hf

/-- The comparison is a quasi-isomorphism on the two full lifted tangle
readings, by the signed relative excision input (F l.254–266). -/
theorem compareHom_quasiIso : (x.compareHom y).QuasiIso := by
  apply comp_quasiIso _ _ _ (E.compare_ff x.obj y.obj)
  apply GComplex.Hom.quasiIso_of_bijective
  have cast_bijective {u u' v v' : F.C.Obj} (hu : u = u') (hv : v = v') :
      Function.Bijective (F.C.castHom hu hv).f := by
    subst u' v'
    exact Function.bijective_id
  exact cast_bijective x.compare_obj y.compare_obj

/-- The length-zero comparison uses the actual joining band, with its full
lift. This is the same insert that satisfies the signed stacking law in #611
(F l.263–266, 562–576). -/
theorem compareHom_pair (band : C.BandTangle (E.profile x.profile) (E.profile y.profile))
    (m : ((x.right y).obj (E.bandObj _ _ band)).V)
    (n : ((x.left y).obj (E.bandObj _ _ band)).V) :
    (x.compareHom y).f ((barPair (x.right y) (x.left y) (E.bandObj _ _ band)).f (m ⊗ₜ[k] n)) =
      (F.C.castHom x.compare_obj y.compare_obj).f
        ((E.insert (x := x.obj) (y := y.obj) band).f (m ⊗ₜ[k] n)) := rfl

variable {D : DGCat k} (J : DGFunctor D (E.bands.Cat x.profile y.profile))
  {R : D.RightModule} {L : D.LeftModule}

/-- Compare the disk presentations over the chosen page index category, then
place their two-sided bar in the full page bar. For the support estimate, the
chosen category consists of planar generators (F l.254–266, X l.2675–2687). -/
noncomputable def compareRecut (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y))) :
    GComplex.Hom (barTensor R L) (F.C.Hom (F.obj a) (F.obj b)) :=
  (x.compareHom y).comp ((J.restrictedBarComparison (x.right y) (x.left y)).comp
    ((barMap (J.restrictRight (x.right y)) l).comp (barMapRight r L)))

/-- Objectwise quasi-isomorphisms of the two coefficient modules give a
comparison on the whole bar. The generator-index change is a separate input
(F l.254–266, X l.2675–2687). -/
theorem compareRecut_quasiIso (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y)))
    (hj : (J.restrictedBarComparison (x.right y) (x.left y)).QuasiIso)
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso) :
    (x.compareRecut y J r l).QuasiIso :=
  comp_quasiIso _ _ (x.compareHom_quasiIso y) (comp_quasiIso _ _ hj
    (comp_quasiIso _ _ (barMap_quasiIso _ l hl) (barMapRight_quasiIso r L hr)))

/-- The coefficient markings on both banks are evaluated on the same actual
band index. `compareHom_pair` identifies the resulting pair with the signed
insert when the index reads a geometric band (F l.263–266). -/
theorem compareRecut_pair (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y))) (c : D.Obj) (m : (R.obj c).V) (n : (L.obj c).V) :
    (x.compareRecut y J r l).f ((barPair R L c).f (m ⊗ₜ[k] n)) =
      (x.compareHom y).f ((barPair (x.right y) (x.left y) (J.obj c)).f
        ((r.app c).f m ⊗ₜ[k] (l.app c).f n)) := by
  change (x.compareHom y).f ((J.restrictedBarComparison (x.right y) (x.left y)).f
    ((barMap (J.restrictRight (x.right y)) l).f
      ((barMapRight r L).f ((barPair R L c).f (m ⊗ₜ[k] n))))) = _
  rw [barMapRight_pair, barMap_pair]
  exact congrArg (x.compareHom y).f (J.restrictedBarComparison_pair (x.right y) (x.left y) c
    ((r.app c).f m) ((l.app c).f n))

/-- The single upper bound in homological degree transports simultaneously
for all quantum degrees (X l.2675–2687). -/
theorem cohHLE_of_recut (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y)))
    (hj : (J.restrictedBarComparison (x.right y) (x.left y)).QuasiIso)
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso)
    {h : ℤ} (bound : (barTensor R L).CohHLE h) :
    (F.C.Hom (F.obj a) (F.obj b)).CohHLE h := by
  intro i q hi
  exact ((x.compareRecut_quasiIso y J r l hj hr hl).Hdeg_eq_bot_iff i q).mp (bound i q hi)

/-- The chain groups vanish above the specified homological degree. -/
private def ChainHLE (A : GComplex k) (n : ℤ) : Prop :=
  ∀ h q, n < h → A.deg h q = ⊥

private theorem tensor_chainHLE {A B : GComplex k} {m n : ℤ}
    (ha : ChainHLE A m) (hb : ChainHLE B n) : ChainHLE (A.tensor B) (m + n) := by
  intro h q hh
  apply le_antisymm _ bot_le
  apply GComplex.tensorDeg_le A B
  intro i j u v hu hv
  by_cases hi : m < i
  · rw [ha i j hi, Submodule.mem_bot] at hu
    rw [hu, TensorProduct.zero_tmul]
    exact zero_mem _
  · rw [hb (h - i) (q - j) (by omega), Submodule.mem_bot] at hv
    rw [hv, TensorProduct.tmul_zero]
    exact zero_mem _

private theorem sum_chainHLE {ι : Type} (A : ι → GComplex k) {n : ℤ}
    (ha : ∀ i, ChainHLE (A i) n) : ChainHLE (GComplex.sum ι A) n := by
  intro h q hh
  apply le_antisymm _ bot_le
  apply GComplex.sum_deg_le (A := A)
  intro i u hu
  rw [ha i h q hh, Submodule.mem_bot] at hu
  rw [hu, map_zero]
  exact zero_mem _

private theorem barT_chainHLE {D : DGCat k} (L : D.LeftModule)
    (hL : ∀ c, ChainHLE (L.obj c) 0) (hD : ∀ c d, ChainHLE (D.Hom c d) 0) :
    ∀ s c, ChainHLE (barT L s c) (-(s : ℤ))
  | 0, c => by simpa only [barT, Nat.cast_zero, neg_zero] using hL c
  | s + 1, c => by
    intro h q hh
    apply sum_chainHLE _ (n := -1 + -(s : ℤ)) _ h q (by omega)
    intro c'
    apply tensor_chainHLE _ (barT_chainHLE L hL hD s c')
    exact fun i j hi => hD c' c (i + 1) j (by omega)

/-- In the page bar, the length-`s` layer is supported in `h ≤ -s` when the
appended coefficients and unsuspended page arrows have no positive `h`
(X l.2675–2686). The estimate is uniform over the quantum degree. -/
theorem pageLayer_deg_eq_bot {D : DGCat k} (R : D.RightModule) (L : D.LeftModule)
    (hR : ∀ c h q, 0 < h → (R.obj c).deg h q = ⊥)
    (hL : ∀ c h q, 0 < h → (L.obj c).deg h q = ⊥)
    (hD : ∀ c d h q, 0 < h → (D.Hom c d).deg h q = ⊥)
    (s : ℕ) (h q : ℤ) (hs : -(s : ℤ) < h) : (barLayer R L s).deg h q = ⊥ := by
  apply sum_chainHLE _ (n := 0 + -(s : ℤ)) _ h q (by omega)
  exact fun c => tensor_chainHLE (hR c) (barT_chainHLE L hL hD s c)

/-- The uniform upper bound survives the full bar realization and the marked
comparison when the appended disk models and page arrow complexes have no
positive homological degrees (X l.2675–2687). -/
theorem cohHLE_of_nonpositive_recut (r : R.Hom (J.restrictRight (x.right y)))
    (l : L.Hom (J.restrictLeft (x.left y)))
    (hj : (J.restrictedBarComparison (x.right y) (x.left y)).QuasiIso)
    (hr : ∀ c, (r.app c).QuasiIso) (hl : ∀ c, (l.app c).QuasiIso)
    (hR : ∀ c h q, 0 < h → (R.obj c).deg h q = ⊥)
    (hL : ∀ c h q, 0 < h → (L.obj c).deg h q = ⊥)
    (hD : ∀ c d h q, 0 < h → (D.Hom c d).deg h q = ⊥) :
    (F.C.Hom (F.obj a) (F.obj b)).CohHLE 0 := by
  apply x.cohHLE_of_recut y J r l hj hr hl
  intro h q hh
  have hd : (barTensor R L).deg h q = ⊥ :=
    sum_chainHLE (barLayer R L) (n := 0)
      (fun s i j hi => pageLayer_deg_eq_bot R L hR hL hD s i j (by omega)) h q hh
  simp [GComplex.Hdeg, hd]

end HomReading
end ExoticS4.MarkedExcision
