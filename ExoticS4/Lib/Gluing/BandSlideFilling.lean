module

public import ExoticS4.Lib.Gluing.BandSlidePrimitive
public import ExoticS4.Lib.Gluing.SweepSegmentReading

/-! # Changing the gap and the appended disk in one chart

F 2564–2574, 2712–2717, 2744–2755, 2770–2772. On a common tensor chart
the two changes give one boundary. The first summand uses the length-one
cyclic recut and the second uses the signed spherical movie homotopy. The
exterior placement may have an arbitrary target.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ExoticS4.SignedBallMarking

open DGCat Strict Strict.Trace SignedSweepReading Gl2.Tangle Movie CategoryTheory TensorProduct

variable {k : Type} [Field k] {T : Gl2DiskTheory k} {A : CoherentDiskAlgebra k T}
  {L : LasagnaTheory k} (M : SignedBallMarking A L)
  {i o : FramedLink} (c : SphericalCobordism i o)

local notation "D" => M.evaluator.signed
local notation "G" => M.evaluator.signed.spherical
local notation "q" => M.evaluator.signed.spherical.quantumDegree c

/-- Compare the two cuts of the regularized sweep with independently
presented isotopic appended disk cylinders. This computes a primitive in the
placed Hom in every Laurent order, with both changes made simultaneously
(F 2712–2717, 2744–2755, 2770–2772). -/
theorem recut_filling_boundary {c' : SphericalCobordism i o} (iso : c.Isotopic c')
    (m : (G).Presentation i o q) (hm : (G).represents m c')
    {C : DGCat k} (P : Bimodule C C) {a b : C.Obj} (f : Segment (C.Hom b a))
    (g : Segment (P.obj a b)) (n : ℤ) {E : GComplex k}
    (place : GComplex.Hom ((complex P).tensor ((D).linkComplex o)) E)
    (x : ((D).linkComplex i).cocycles) :
    let V := Diagram.vacuum (P := (D).pigments) (k := k)
    let K := ((G).diagram i).diagram.complex
    let N := ((G).diagram o).diagram.complex
    let film := ((G).film m).rawMap (D).signedMovies.eventMap ≫ ((G).targetNormalization o q).hom
    let y : ((D).linkComplex o).V := (M.cylinderAction c).f x.val
    let y' : ((D).linkComplex o).V := (FoamCat.Reduced.fillingAction V q film).f x.val
    ∃ H ∈ (FoamCat.Reduced.homComplex K N).deg (-1) q,
      E.d (place.f (recutChain P f g n ⊗ₜ[k] y +
        (closeSegments P f g false n).val ⊗ₜ[k] FoamCat.Reduced.homCompL V K N H x.val)) =
        place.f ((closeSegments P f g true n).val ⊗ₜ[k] y) -
          place.f ((closeSegments P f g false n).val ⊗ₜ[k] y') := by
  obtain ⟨H, hd, eq⟩ := M.cylinderAction_isotopic c iso m hm
  let R := reading P f g (GComplex.Hom.id (complex P)) false
  have parity : (complex P).sgn (closeSegments P f g false n).val =
      (closeSegments P f g false n).val := by
    simpa only [R, reading, Int.negOnePow_even _ (show Even (-2 * n) from ⟨-n, by omega⟩),
      Units.val_one, one_zsmul] using (complex P).sgn_deg _ _ _ (R.cycle_deg n)
  have closed : ((D).linkComplex o).d ((M.cylinderAction c).f x.val) = 0 :=
    (M.cylinderAction c).map_closed x.property
  have dx : ((D).linkComplex i).d x.val = 0 := x.property
  have dh := eq x.val
  simp only [dx, map_zero, add_zero] at dh
  refine ⟨H, hd, ?_⟩
  rw [← place.comm_apply, map_add, GComplex.tensor_d_tmul, GComplex.tensor_d_tmul]
  simp only [recutChain_boundary, closed, TensorProduct.tmul_zero, add_zero, parity,
    show (complex P).d (closeSegments P f g false n).val = 0 from
      (closeSegments P f g false n).property,
    TensorProduct.zero_tmul, zero_add, dh, TensorProduct.sub_tmul, TensorProduct.tmul_sub,
    sub_add_sub_cancel, map_sub]

end ExoticS4.SignedBallMarking
