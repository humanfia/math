-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/CubePrismDeformation.lean, DifferentialGeometry/Topology/Homotopy/CubePathExtension.lean, DifferentialGeometry/Topology/Homotopy/ExtensionUniqueness.lean, DifferentialGeometry/Topology/Homotopy/TransportComposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.Basic
import Submission.DG.Topology.Homotopy.CubePrismImage
import Mathlib.Topology.Piecewise
import Submission.DG.Topology.Homotopy.LoopTopology

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubePrismDeformation.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology



def cubePrismDeformation (n : ℕ) :
    (ContinuousMap.id (unitInterval × (Fin (n + 1) → unitInterval))).HomotopyRel
      ⟨cubePrismRetract n, continuous_cubePrismRetract n⟩
        {z | z.1 = 0 ∨ z.2 ∈ Cube.boundary (Fin (n + 1))} where
  toFun z := (Set.Icc.convexComb z.2.1 (cubePrismRetract n z.2).1 z.1,
    fun i => Set.Icc.convexComb (z.2.2 i) ((cubePrismRetract n z.2).2 i) z.1)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact Set.Icc.continuous_convexComb_prod.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (((continuous_cubePrismRetract n).fst.comp continuous_snd).prodMk continuous_fst))
    · apply continuous_pi
      intro i
      exact Set.Icc.continuous_convexComb_prod.comp
        (((continuous_apply i).comp (continuous_snd.comp continuous_snd)).prodMk
          ((((continuous_apply i).comp (continuous_cubePrismRetract n).snd).comp
            continuous_snd).prodMk continuous_fst))
  map_zero_left z := by
    simp only [Set.Icc.convexComb_zero]
    rfl
  map_one_left z := by
    simp only [Set.Icc.convexComb_one]
    rfl
  prop' s z hz := by
    have hR : cubePrismRetract n z = z := by
      rcases hz with hz | hz
      · have heq : z = (0, z.2) := Prod.ext hz rfl
        rw [heq]
        exact cubePrismRetract_bottom n _
      · exact cubePrismRetract_side n z.1 z.2 hz
    change (Set.Icc.convexComb z.1 (cubePrismRetract n z).1 s,
      fun i => Set.Icc.convexComb (z.2 i) ((cubePrismRetract n z).2 i) s) = z
    simp only [hR, Set.Icc.convexComb_eq]

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubePrismDeformation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubePathExtension.lean ======
section








noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}



def cubePathExtension (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (z : unitInterval × (Fin (n + 1) → unitInterval)) : X :=
  if cubeRadius n z.2 ≤ 1 - z.1.val / 2 then Γ (cubePrismRetract n z).2
  else p (cubePrismRetract n z).1


theorem cubePathExtension_interface (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (z : unitInterval × (Fin (n + 1) → unitInterval))
    (hz : cubeRadius n z.2 = 1 - z.1.val / 2) :
    Γ (cubePrismRetract n z).2 = p (cubePrismRetract n z).1 := by
  rw [GenLoop.boundary Γ _ (cubePrismRetract_position_boundary n z hz.ge),
    cubePrismRetract_time_zero n z hz.le, p.source]



theorem continuous_cubePathExtension_joint (n : ℕ) :
    Continuous (fun z : (Path x y × GenLoop (Fin (n + 1)) X x) ×
      (unitInterval × (Fin (n + 1) → unitInterval)) =>
        cubePathExtension n z.1.1 z.1.2 z.2) := by
  apply Continuous.if
  · intro z hz
    have heq := frontier_le_subset_eq
      ((continuous_cubeRadius n).comp (continuous_snd.comp continuous_snd))
      (continuous_const.sub
        ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div_const 2)) hz
    exact cubePathExtension_interface n z.1.1 z.1.2 z.2 heq
  · exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_cubePrismRetract n).snd.comp continuous_snd))
  · exact (Path.continuous_uncurry_iff.mpr continuous_id).comp
      ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_cubePrismRetract n).fst.comp continuous_snd))

theorem continuous_cubePathExtension (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) : Continuous (cubePathExtension n p Γ) := by
  exact (continuous_cubePathExtension_joint (X := X) (x := x) (y := y) n).comp
    (f := fun z => ((p, Γ), z)) (continuous_const.prodMk continuous_id)


theorem cubePathExtension_zero (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x)
    (v : Fin (n + 1) → unitInterval) : cubePathExtension n p Γ (0, v) = Γ v := by
  have hc : cubeRadius n v ≤ 1 - (0 : ℝ) / 2 := by
    simpa only [zero_div, sub_zero] using cubeRadius_le_one n v
  change (if cubeRadius n v ≤ 1 - (0 : ℝ) / 2 then Γ (cubePrismRetract n (0, v)).2
    else p (cubePrismRetract n (0, v)).1) = Γ v
  rw [ite_eq_left hc, cubePrismRetract_bottom]



theorem cubePathExtension_boundary (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) (t : unitInterval)
    (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    cubePathExtension n p Γ (t, v) = p t := by
  unfold cubePathExtension
  rw [cubePrismRetract_side n t v hv]
  split_ifs with h
  · have hrad := (cubeRadius_eq_one_iff n v).mpr hv
    have ht : t = 0 := Subtype.ext (show t.val = (0 : ℝ) by
      have ht0 := t.property.1
      change cubeRadius n v ≤ 1 - t.val / 2 at h
      rw [hrad] at h
      linarith)
    rw [ht, p.source, GenLoop.boundary Γ v hv]
  · rfl


def genLoopTransport (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x) :
    GenLoop (Fin (n + 1)) X y :=
  ⟨⟨fun v => cubePathExtension n p Γ (1, v),
    (continuous_cubePathExtension n p Γ).comp (continuous_const.prodMk continuous_id)⟩,
    fun v hv => (cubePathExtension_boundary n p Γ 1 v hv).trans p.target⟩

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubePathExtension.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/ExtensionUniqueness.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}



private theorem cubePathExtension_retract_eq (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x)
    (F : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (h0 : ∀ v, F (0, v) = Γ v)
    (hb : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t)
    (z : unitInterval × (Fin (n + 1) → unitInterval)) :
    F (cubePrismRetract n z) = cubePathExtension n p Γ z := by
  unfold cubePathExtension
  split_ifs with h
  · have ht := cubePrismRetract_time_zero n z h
    have heq : cubePrismRetract n z = (0, (cubePrismRetract n z).2) := Prod.ext ht rfl
    rw [heq]
    exact h0 _
  · exact hb _ _ (cubePrismRetract_position_boundary n z (le_of_not_ge h))



theorem genLoopTransport_extension_unique (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) (Δ : GenLoop (Fin (n + 1)) X y)
    (F : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (h0 : ∀ v, F (0, v) = Γ v) (h1 : ∀ v, F (1, v) = Δ v)
    (hb : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t) :
    GenLoop.Homotopic Δ (genLoopTransport n p Γ) := by
  refine ⟨{
    toFun := fun z => F (cubePrismDeformation n (z.1, (1, z.2)))
    continuous_toFun := F.continuous.comp ((cubePrismDeformation n).continuous.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro v
    rw [(cubePrismDeformation n).apply_zero]
    exact h1 v
  · intro v
    rw [(cubePrismDeformation n).apply_one]
    exact cubePathExtension_retract_eq n p Γ F h0 hb (1, v)
  · intro s v hv
    change F (cubePrismDeformation n (s, (1, v))) = Δ v
    rw [(cubePrismDeformation n).eq_fst s (show (1, v) ∈
      {z : unitInterval × (Fin (n + 1) → unitInterval) |
        z.1 = 0 ∨ z.2 ∈ Cube.boundary (Fin (n + 1))} from Or.inr hv)]
    exact h1 v



theorem genLoopTransport_refl_homotopic (n : ℕ) (Γ : GenLoop (Fin (n + 1)) X x) :
    GenLoop.Homotopic (genLoopTransport n (Path.refl x) Γ) Γ := by
  exact (genLoopTransport_extension_unique n (Path.refl x) Γ Γ
    (Γ.val.comp ContinuousMap.snd) (fun _ => rfl) (fun _ => rfl)
      (fun _ v hv => GenLoop.boundary Γ v hv)).symm

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/ExtensionUniqueness.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/TransportComposition.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y z : X}



def cubePathHomotopy (n : ℕ) (p : Path x y) (Γ : GenLoop (Fin (n + 1)) X x) :
    Γ.val.Homotopy (genLoopTransport n p Γ).val where
  toContinuousMap := ⟨cubePathExtension n p Γ, continuous_cubePathExtension n p Γ⟩
  map_zero_left := cubePathExtension_zero n p Γ
  map_one_left _ := rfl


theorem cubePathHomotopy_boundary (n : ℕ) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) (t : unitInterval)
    (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    cubePathHomotopy n p Γ (t, v) = p t := cubePathExtension_boundary n p Γ t v hv



theorem genLoopTransport_trans_homotopic (n : ℕ) (p : Path x y) (q : Path y z)
    (Γ : GenLoop (Fin (n + 1)) X x) :
    GenLoop.Homotopic (genLoopTransport n q (genLoopTransport n p Γ))
      (genLoopTransport n (p.trans q) Γ) := by
  let H := (cubePathHomotopy n p Γ).trans (cubePathHomotopy n q (genLoopTransport n p Γ))
  apply genLoopTransport_extension_unique n (p.trans q) Γ _ H.toContinuousMap
    H.apply_zero H.apply_one
  intro t v hv
  change H (t, v) = (p.trans q) t
  simp only [H, ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
  split_ifs
  · exact cubePathHomotopy_boundary n p Γ _ v hv
  · exact cubePathHomotopy_boundary n q (genLoopTransport n p Γ) _ v hv

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/TransportComposition.lean ======
