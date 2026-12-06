module

public import ExoticS4.Paper.MeridionalBendCalibration

/-!
# The remaining scalar in one-core excision

The pairwise C9 record has independent normalization freedom even when the disk
movies and their bends are fixed. The marked stationary disk fixes exactly one
scalar on the positive-core pair (X 1752–1765, F 263–266). This changes a raw
comparison if necessary. Identifying the physical gluing with this normalization
requires the independent stationary-cylinder test.
-/

@[expose] public noncomputable section

namespace ExoticS4.MarkedMeridionalCut

open DGCat
variable {k : Type} [Field k]

private def scaleChain {X Y : GComplex k} (c : kˣ) (f : GComplex.Hom X Y) :
    GComplex.Hom X Y where
  f := (c : k) • f.f
  comm := LinearMap.ext fun x => (congrArg ((c : k) • ·) (f.comm_apply x)).trans
    (Y.d.map_smul (c : k) (f.f x)).symm
  deg_le h q _ hx := (Y.deg h q).smul_mem (c : k) (f.deg_le h q hx)

private theorem scaleChain_mapH {X Y : GComplex k} (c : kˣ) (f : GComplex.Hom X Y) (x : X.H) :
    (scaleChain c f).mapH x = (c : k) • f.mapH x := by
  obtain ⟨u, hu, rfl⟩ := GComplex.exists_cls x
  rfl

private def factor (c : kˣ) (P Q : List Bool) : kˣ :=
  if P = [true] ∧ Q = [true] then c else 1

variable {T : Gl2DiskTheory k} {A : AnnularTheory k}

/-- Rescale the raw C9 comparison only at the positive-core pair, in all bar
lengths. This preserves the pairwise quasi-isomorphism and the graded closure
spans (X 1752–1765). -/
@[no_expose] def scalePositive (C : AnnularComparison T A) (c : kˣ) : AnnularComparison T A where
  glue P Q m hm hw := scaleChain (factor c P Q) (C.glue P Q m hm hw)
  glue_quasiIso P Q m hm hw := by
    change Function.Bijective _
    simpa only [Function.Bijective, Function.Injective, Function.Surjective, Function.comp_apply,
      scaleChain_mapH] using
      (IsUnit.smul_bijective (β := (A.Ann.Hom (A.core P) (A.core Q)).H) (factor c P Q).isUnit).comp
        (C.glue_quasiIso P Q m hm hw)
  incompatible := C.incompatible
  closure_span P Q m hm hw q := (C.closure_span P Q m hm hw q).trans <| iSup_mono fun a => by
    rintro _ ⟨x, hx, rfl⟩
    let s := factor c P Q
    refine ⟨(↑s⁻¹ : k) • x, (Submodule.smul_mem _ _ hx), ?_⟩
    simp only [GComplex.Hom.mapH_comp, scaleChain_mapH, map_smul, smul_smul, s,
      Units.inv_mul, one_smul]

variable {G : DerivedGluingTheory k} (C : AnnularComparison G.gl2 A)
local notation "arc" => Matching.oneArc
local notation "e" => DGCat.id (DGCat.cohomologyCategory A.Ann) (A.core [true])
local notation "close" => fun K => closeBall G K (P := [true]) (Q := [true]) rfl rfl arc

/-- The positive pair scales by the same constant on the closure of every
rounded ball, including the stationary one (X 1752–1760). -/
theorem close_scalePositive (c : kˣ) (x : Rounded G arc arc) :
    close (scalePositive C c) x = (c : k) • close C x :=
  scaleChain_mapH (factor c [true] [true]) _ _

variable {K : GeometricBendMarking G} (S : StationaryCore K)

/-- Starting with any raw comparison, both identities calibrate the same
specified filling for exactly one scalar change at the positive pair. No
new disk data or multiplication on fillings are chosen (X 1752–1765). -/
theorem StationaryCore.unique_normalization :
    ∃! c : kˣ, close (scalePositive C c) (Skein.mk S.ball) = e := by
  let u := Skein.mk (A := G.lasagna.algebra) S.ball
  obtain ⟨c, hc⟩ := core_unit_multiple C u S.disk_unit
  have he : e ≠ 0 := id_ne_zero_of_rank _ _ ((A.end_rank 1).trans catalan_one)
  have hcz : c ≠ 0 := fun h => he (hc.symm.trans (h ▸ zero_smul k (close C u)))
  have hu : close C u ≠ 0 := fun h => he (hc.symm.trans ((congrArg (c • ·) h).trans (smul_zero c)))
  refine ⟨Units.mk0 c hcz, (close_scalePositive C _ u).trans hc, fun s hs => ?_⟩
  exact Units.ext (smul_left_injective k hu (((close_scalePositive C s u).symm.trans hs).trans
    hc.symm))

/-- At the resulting comparison the independently sewn double insertion is
the annular identity, and actual annular composition agrees on the whole
one-core scalar line (X 1758–1765, F 1299–1302). -/
theorem StationaryCore.exists_normalized_scalar_sewing :
    let u := Skein.mk S.ball
    let H := ((G.gl2.disk 1).Hom (G.gl2.web arc) (G.gl2.web arc)).Hdeg 0 0
    ∃ c : kˣ, let f := close (scalePositive C c)
      f u = e ∧ f (S.sew u u) = e ∧ ∀ x y, unbend G arc arc x ∈ H → unbend G arc arc y ∈ H →
        f (S.sew y x) = A.Ann.cohomologyCategory.compL _ _ _ (f y) (f x) := by
  obtain ⟨c, hc, _⟩ := S.unique_normalization C
  have hd := (congrArg (close (scalePositive C c)) S.sew_unit).trans hc
  have test := (congrArg (close (scalePositive C c)) S.sew_unit).trans
    ((core_identity_iff_idempotent (scalePositive C c) _ S.disk_unit).mp hc).symm
  exact ⟨c, hc, hd, ((S.double_insertion_iff (scalePositive C c)).mp test).2⟩

include C in
/-- Even with *both* disk bends and every ball fixed, raw C9 can reverse
the closed stationary identity. The missing normalization therefore belongs
to the annular placement as well (F 263–266, X 1752–1760). -/
theorem StationaryCore.opposite_closures [CharZero k] :
    ∃ Cpos Cneg : AnnularComparison G.gl2 A, let u := Skein.mk S.ball
      close Cpos u = e ∧ close Cneg u = -e ∧ -e ≠ e := by
  obtain ⟨c, hc, _⟩ := S.unique_normalization C
  let Kpos := scalePositive C c
  refine ⟨Kpos, scalePositive Kpos (-1), hc, ?_, fun h => ?_⟩
  · simpa only [Units.val_neg, Units.val_one, neg_one_smul, hc, Kpos] using
      close_scalePositive Kpos (-1) (Skein.mk S.ball)
  · exact id_ne_zero_of_rank _ _ ((A.end_rank 1).trans catalan_one)
      ((smul_eq_zero.mp ((two_smul k e).trans (neg_eq_iff_add_eq_zero.mp h))).resolve_left
        two_ne_zero)

end ExoticS4.MarkedMeridionalCut
