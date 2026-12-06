/-
The actual lifted ends of a ball-free strip, including strips with an interior Morse
critical point (F l.220–228, 578–586, 692–698).
-/
module

public import ExoticS4.Lib.Gluing.CollaredCut
public import ExoticS4.Lib.Movie.OrderedCutCylinder

/-!
# End restrictions of a lifted strip

The strip and both cut tangles read the same collapse and path of the filling.
The sphere birth illustrates why the underlying sheet can change between its ends.
-/

@[expose] public noncomputable section

namespace ExoticS4.Movie.OrderedCutCylinder

variable {M : Type}

section LiftedEnds

variable [TopologicalSpace M]
  {X : ClosedSmooth4} {H : FramedLink → Type} {o : X.Orientation} {c : SurfaceData X}

/-- Inclusion of a time slice in the normalized strip (F l.692–698). -/
def endSlice (t : unitInterval) : C(M, M × unitInterval) :=
  ⟨fun x => (x, t), continuous_id.prodMk continuous_const⟩

/-- If the end of the actual strip parametrizes the cut, its collapse and entire Thom
path agree with the filling's lifted cut tangle in that parametrization
(F l.223–228, 275–280, 692–698). -/
theorem lift_reads_at_end (F : Filling H X o c) {T : ThomModel}
    (L : FramedLift T (F.surface.pullback (Subtype.val : F.Exterior → X)))
    (embed : C(M × ℝ, X)) (lower upper : M → ℝ) (hl : Continuous lower) (hu : Continuous upper)
    (clear : ∀ p : M × unitInterval, embed (place lower upper (p.1, p.2)) ∈ F.Exterior)
    {cut : Cut X} (hcut : F.TransverseAt cut) (param : C(M, cut.Face)) (t : unitInterval)
    (hparam : ∀ x, embed (place lower upper (x, t)) = (param x : X)) :
    Cut.Seam.ProductCollar.Reads (endSlice t) (lift F L embed lower upper hl hu clear)
      ((CutTangle.ofFilling hcut L).lift.pullback param) := by
  have hincl : ∀ x, includeExterior F embed lower upper hl hu clear (endSlice t x) =
      hcut.includeExterior (param x) := fun x => Subtype.ext (hparam x)
  exact ⟨congrArg F.surface.pullback (funext hparam),
    fun x => congrArg L.collapse (hincl x),
    fun s x => congrArg (fun p => L.path (s, p)) (hincl x)⟩

end LiftedEnds

/-- An intervening cylinder whose endpoint carriers differ in the common base
cannot be a product sheet over that base. In particular the disk birth used to
compare independent roundings cannot be replaced by a stationary cylinder
(F l.578–586, 692–698). -/
theorem no_product_of_different_ends {W : Type} (S : SurfaceData W) (embed : M × ℝ → W)
    (lower upper : M → ℝ)
    (hne : (S.pullback (fun x => embed (x, lower x))).carrier ≠
      (S.pullback (fun x => embed (x, upper x))).carrier)
    (A : SurfaceData M) : surface S embed lower upper ≠ A.pullback Prod.fst := by
  intro h
  exact hne (congrArg SurfaceData.carrier <|
    (surface_ends S embed lower upper).1.symm.trans <|
      (congrArg (fun B : SurfaceData (M × unitInterval) => B.pullback (fun x => (x, 0)))
        h).trans <|
        (congrArg (fun B : SurfaceData (M × unitInterval) => B.pullback (fun x => (x, 1)))
          h.symm).trans (surface_ends S embed lower upper).2)

/-- The local normal equation on the first rounded face of the three-cap test.
The last coordinate is height and the third spatial coordinate vanishes
along the sphere (F l.692–698, 709–713). -/
def roundingSphere : SurfaceData ((ℝ × ℝ × ℝ) × ℝ) where
  carrier := {z | z.1.2.2 = 0 ∧ z.1.1 ^ 2 + z.1.2.1 ^ 2 + z.2 ^ 2 = 1}
  f z := WithLp.toLp 2 ![z.1.2.2, z.1.1 ^ 2 + z.1.2.1 ^ 2 + z.2 ^ 2 - 1]

/-- The local strip from height `-2` to the equator cannot be read as a
product. The lower end misses the sphere and the equator contains `(1,0,0)`
(F l.692–698, 709–713). -/
theorem roundingSphere_strip_ne_product (A : SurfaceData (ℝ × ℝ × ℝ)) :
    surface roundingSphere id (fun _ => -2) (fun _ => 0) ≠ A.pullback Prod.fst := by
  apply no_product_of_different_ends
  intro h
  have hpoint := Set.ext_iff.mp h ((1 : ℝ), (0 : ℝ), (0 : ℝ))
  norm_num [SurfaceData.pullback, roundingSphere] at hpoint

end ExoticS4.Movie.OrderedCutCylinder
