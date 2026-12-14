import ExoticS4.Paper.Manifold.FourPlatExteriorMarking
import ExoticS4.Paper.Manifold.SatelliteExteriorConnected

/-!
# Path classes in the compact four-plat exterior

The compact exterior inclusion into the spherical link complement is surjective
on path classes between compact exterior points (X, lines 953–961).
-/

namespace ExoticS4.KnotBar.Satellite.FourPlat

/-- Given a path `γ` in the spherical link complement between images of compact exterior points
`x` and `y`, `γ` is homotopic relative to its endpoints to the inclusion of a compact exterior path
(Paper X, §3.1, lines 953–961). -/
theorem exists_exteriorPath_homotopic {x y : Exterior}
    (γ : Path (exteriorInComplement x) (exteriorInComplement y)) :
    ∃ a : Path x y, (a.map exteriorInComplement.continuous).Homotopic γ := by
  let _ := ExoticS4.KnotBar.FourPlat.exterior_pathConnected
  let b := PathConnectedSpace.somePath x y
  let b' := b.map exteriorInComplement.continuous
  obtain ⟨g, hg⟩ := (exterior_inclusion_pi1_bijective x).2
    (MulOpposite.unop (pathClass (γ.trans b'.symm)))
  obtain ⟨τ, hτ⟩ := pathClass_surjective x (MulOpposite.op g)
  have he : pathClass (τ.map exteriorInComplement.continuous) =
      pathClass (γ.trans b'.symm) := by
    rw [← PathGroup.map_pathClass, hτ]
    exact congrArg MulOpposite.op hg
  refine ⟨τ.trans b, ?_⟩
  rw [Path.map_trans]
  exact ((pathClass_eq_iff.mp he).hcomp (Path.Homotopic.refl b')).trans <|
    (Path.Homotopic.trans_assoc γ b'.symm b').trans <|
      ((Path.Homotopic.refl γ).hcomp (Path.Homotopic.symm_trans b')).trans
        (Path.Homotopic.trans_refl γ)

end ExoticS4.KnotBar.Satellite.FourPlat
