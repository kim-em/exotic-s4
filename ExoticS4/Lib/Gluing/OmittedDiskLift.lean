module

public import ExoticS4.Lib.Gluing.OmittedDisk
public import ExoticS4.Lib.Gluing.VacuumLiftExtension

/-!
# Restoring vacuum caps on a lifted page

Extend the normal collapse and the entire Thom path on the common exterior
across each missed cap (F l.2707–2717). The boundary path must already be the
vacuum at all times. The tube is required to lie in the interior of the exterior.
-/

@[expose] public noncomputable section

namespace ExoticS4.FramedLift

open Set
open scoped Topology unitInterval

variable {W : Type} [TopologicalSpace W] {T : ThomModel} {S : SurfaceData W}

/-- Cutting and restoring a vacuum bank gives back the entire original lift
when it is already vacuum outside the interior (F l.223–228, 2707–2717). -/
theorem extendVacuum_pullback_eq (L : FramedLift T S) {A : Set W} (hA : IsClosed A)
    (hs : S.carrier ⊆ A) (hTube : L.tube ⊆ interior A)
    (hPath : ∀ s x, x ∉ interior A → L.path (s, x) = T.zero) :
    extendVacuum hA hs (L.pullback ⟨Subtype.val, continuous_subtypeVal⟩)
        (fun _ h => hTube h) (fun s x hx => hPath s x hx) = L := by
  classical
  exact ext_data
    (fun x => (em (x ∈ A)).elim
      (extendVacuum_collapse_on hA hs _ _ _)
      (fun hx => (extendVacuum_collapse_off hA hs _ _ _ hx).trans
        (L.outside x fun ht => hx (interior_subset (hTube ht))).symm))
    (Set.Subset.antisymm (fun _ ⟨_, h, e⟩ => e ▸ h)
      (fun x hx => ⟨⟨x, interior_subset (hTube hx)⟩, hx, rfl⟩))
    (fun s x => (em (x ∈ A)).elim
      (extendVacuum_path_on hA hs _ _ _ s)
      (fun hx => (extendVacuum_path_off hA hs _ _ _ s hx).trans
        (hPath s x fun h => hx (interior_subset h)).symm))

section NestedBanks

variable {B : Set W} (hB : IsClosed B) (hS : S.carrier ⊆ B)
  (L : FramedLift T (S.pullback (Subtype.val : B → W)))
  (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior B)
  (hPath : ∀ s (x : B), (x : W) ∉ interior B → L.path (s, x) = T.zero)

private theorem interior_bank_overlap {A : Set W} {x : A} (hx : (x : W) ∈ interior B) :
    x ∈ interior ((Subtype.val : A → W) ⁻¹' B) :=
  interior_maximal (preimage_mono interior_subset)
    (isOpen_interior.preimage continuous_subtypeVal) hx

/-- Extend the common exterior lift only as far as the intermediate bank.
The restriction of the common exterior to that bank is read with its
original ambient coordinates (F l.2707–2717). -/
def extendVacuumWithin (A : Set W) :
    FramedLift T (S.pullback (Subtype.val : A → W)) :=
  let toExterior : C((Subtype.val : A → W) ⁻¹' B, B) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  extendVacuum (hB.preimage continuous_subtypeVal) (preimage_mono hS)
    (L.pullback toExterior)
    (fun x hx => by exact interior_bank_overlap (hTube (toExterior x) hx))
    (fun s x hx => by
      exact hPath s (toExterior x) fun h => hx (interior_bank_overlap h))

/-- The intermediate extension reads the collapse, tube, and whole path of
the full extension at the actual points of its bank (F l.2707–2717). -/
theorem extendVacuumWithin_eq (A : Set W) :
    extendVacuumWithin hB hS L hTube hPath A =
      (extendVacuum hB hS L hTube hPath).pullback ⟨Subtype.val, continuous_subtypeVal⟩ := by
  refine ext_data ?_ ?_ ?_
  · exact fun _ => rfl
  · exact Set.Subset.antisymm
      (fun _ ⟨y, hy, e⟩ => ⟨⟨y.val.val, y.property⟩, hy, congrArg Subtype.val e⟩)
      (fun x ⟨y, hy, e⟩ =>
        have ey : (y : W) = (x : W) := e
        have hx : (x : W) ∈ B := ey ▸ y.property
        have he : y = ⟨x.val, hx⟩ := Subtype.ext ey
        have hm : (⟨x.val, hx⟩ : B) ∈ L.tube := he ▸ hy
        ⟨⟨x, hx⟩, hm, rfl⟩)
  exact fun _ _ => rfl

private theorem extendVacuum_tube_interior :
    (extendVacuum hB hS L hTube hPath).tube ⊆ interior B :=
  fun _ ⟨x, hx, e⟩ => e ▸ hTube x hx

private theorem extendVacuum_vacuumPath (s : unitInterval) {x : W} (hx : x ∉ interior B) :
    (extendVacuum hB hS L hTube hPath).path (s, x) = T.zero :=
  (em (x ∈ B)).elim
    (fun h => (extendVacuum_path_on hB hS L hTube hPath s h).trans (hPath s ⟨x, h⟩ hx))
    (extendVacuum_path_off hB hS L hTube hPath s)

/-- Restore the vacuum regions in two steps through an intermediate closed
bank containing the common exterior (F l.2707–2717). -/
def extendVacuumVia {A : Set W} (hA : IsClosed A) (hBA : B ⊆ A) : FramedLift T S :=
  extendVacuum hA (hS.trans hBA) (extendVacuumWithin hB hS L hTube hPath A)
    (fun x hx => by
      exact
        have ht : x ∈ ((extendVacuum hB hS L hTube hPath).pullback
            ⟨Subtype.val, continuous_subtypeVal⟩).tube :=
          (congrArg FramedLift.tube (extendVacuumWithin_eq hB hS L hTube hPath A)) ▸ hx
        interior_mono hBA (extendVacuum_tube_interior hB hS L hTube hPath ht))
    (fun s x hx => by
      exact (congrArg (fun M => M.path (s, x)) (extendVacuumWithin_eq hB hS L hTube hPath A)).trans
        (extendVacuum_vacuumPath hB hS L hTube hPath s (fun h => hx (interior_mono hBA h))))

/-- The two-step restoration gives the same full lift as restoring the
vacuum complement at once (F l.2707–2717). -/
theorem extendVacuumVia_eq {A : Set W} (hA : IsClosed A) (hBA : B ⊆ A) :
    extendVacuumVia hB hS L hTube hPath hA hBA = extendVacuum hB hS L hTube hPath := by
  unfold extendVacuumVia
  let full := extendVacuum hB hS L hTube hPath
  suffices h : ∀ (M : FramedLift T (S.pullback (Subtype.val : A → W)))
    (ht : ∀ x ∈ M.tube, (x : W) ∈ interior A)
    (hp : ∀ s (x : A), (x : W) ∉ interior A → M.path (s, x) = T.zero),
    M = full.pullback ⟨Subtype.val, continuous_subtypeVal⟩ →
      extendVacuum hA (hS.trans hBA) M ht hp = full from
    h _ _ _ (extendVacuumWithin_eq hB hS L hTube hPath A)
  rintro M ht hp rfl
  exact extendVacuum_pullback_eq full hA (hS.trans hBA)
    ((extendVacuum_tube_interior hB hS L hTube hPath).trans (interior_mono hBA))
    (fun s _ hx => extendVacuum_vacuumPath hB hS L hTube hPath s
      (fun h' => hx (interior_mono hBA h')))

end NestedBanks

end ExoticS4.FramedLift

namespace ExoticS4.PageDisk

open Set
open scoped Topology unitInterval

variable {Q W : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [TopologicalSpace W]
  {T : ThomModel} {S : SurfaceData W}

/-- The preimage of the page with two open disks removed (F l.2712–2717). -/
def omittedExterior (D E : PageDisk (Q := Q)) (π : C(W, Q)) : Set W :=
  π ⁻¹' (D.opening ∪ E.opening)ᶜ

/-- The common exterior retains the boundaries of the omitted regions
(F l.2712–2717). -/
theorem isClosed_omittedExterior (D E : PageDisk (Q := Q)) (π : C(W, Q)) :
    IsClosed (D.omittedExterior E π) :=
  (D.isOpen_opening.union E.isOpen_opening).isClosed_compl.preimage π.continuous

/-- The carrier lies in the common exterior if both closed disks miss its
projection (F l.2712–2717). -/
theorem carrier_subset_omittedExterior (D E : PageDisk (Q := Q)) (π : C(W, Q))
    (hD : D.Misses (π '' S.carrier)) (hE : E.Misses (π '' S.carrier)) :
    S.carrier ⊆ D.omittedExterior E π :=
  fun x hx => show π x ∉ D.opening ∪ E.opening from fun h =>
    h.elim (fun hd => Set.disjoint_left.mp hD (D.opening_subset_cap hd) ⟨x, hx, rfl⟩)
      (fun he => Set.disjoint_left.mp hE (E.opening_subset_cap he) ⟨x, hx, rfl⟩)

variable (D E : PageDisk (Q := Q)) (π : C(W, Q))
  (hD : D.Misses (π '' S.carrier)) (hE : E.Misses (π '' S.carrier))
  (L : FramedLift T (S.pullback (pageRegion π (D.opening ∪ E.opening)ᶜ)))
  (hTube : ∀ x ∈ L.tube, (x : W) ∈ interior (D.omittedExterior E π))
  (hPath : ∀ s (x : D.omittedExterior E π),
    (x : W) ∉ interior (D.omittedExterior E π) → L.path (s, x) = T.zero)

/-- The two restorations extend the actual common exterior lift through the
two different singly punctured pages, then to the full page (F l.2712–2717). -/
def restoreLiftOrders : FramedLift T S × FramedLift T S :=
  ⟨FramedLift.extendVacuumVia (D.isClosed_omittedExterior E π)
      (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
      (E.isOpen_opening.isClosed_compl.preimage π.continuous)
      (fun _ hx he => hx (Or.inr he)),
    FramedLift.extendVacuumVia (D.isClosed_omittedExterior E π)
      (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
      (D.isOpen_opening.isClosed_compl.preimage π.continuous)
      (fun _ hx hd => hx (Or.inl hd))⟩

/-- Both orders give back the same normal tube, collapse, and full Thom path
(F l.2707–2717). -/
theorem restoreLiftOrders_agree :
    (D.restoreLiftOrders E π hD hE L hTube hPath).1 =
      (D.restoreLiftOrders E π hD hE L hTube hPath).2 :=
  (FramedLift.extendVacuumVia_eq (D.isClosed_omittedExterior E π)
    (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
    (E.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx he => hx (Or.inr he))).trans
  (FramedLift.extendVacuumVia_eq (D.isClosed_omittedExterior E π)
    (D.carrier_subset_omittedExterior E π hD hE) L hTube hPath
    (D.isOpen_opening.isClosed_compl.preimage π.continuous)
    (fun _ hx hd => hx (Or.inl hd))).symm

end ExoticS4.PageDisk
