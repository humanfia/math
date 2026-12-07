-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homotopy/CubeConcatenation.lean, DifferentialGeometry/Topology/Homotopy/TransportContinuity.lean, DifferentialGeometry/Topology/Homotopy/BasepointTransport.lean, DifferentialGeometry/Topology/Homotopy/BasepointGroup.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.Piecewise
import Submission.DG.Topology.Homotopy.TransportComposition
import Submission.DG.Topology.Homotopy.Map
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homotopy/CubeConcatenation.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}



def cubeConcatValue (n : ℕ) (i : Fin (n + 1))
    (F G : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (z : unitInterval × (Fin (n + 1) → unitInterval)) : X :=
  if (z.2 i).val ≤ 1 / 2 then
    F (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * (z.2 i).val)))
  else G (z.1, Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * (z.2 i).val - 1)))



theorem continuous_cubeConcatValue (n : ℕ) (i : Fin (n + 1)) (p : Path x y)
    (F G : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (hF : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t)
    (hG : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → G (t, v) = p t) :
    Continuous (cubeConcatValue n i F G) := by
  apply Continuous.if
  · intro z hz
    have heq := frontier_le_subset_eq
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
      (continuous_const (y := (1 / 2 : ℝ))) hz
    change (z.2 i).val = (1 / 2 : ℝ) at heq
    have hbF : Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * (z.2 i).val)) ∈
        Cube.boundary (Fin (n + 1)) := by
      refine ⟨i, Or.inr ?_⟩
      simp only [Function.update_self]
      norm_num [heq, Set.projIcc]
    have hbG : Function.update z.2 i (Set.projIcc 0 1 zero_le_one (2 * (z.2 i).val - 1)) ∈
        Cube.boundary (Fin (n + 1)) := by
      refine ⟨i, Or.inl ?_⟩
      simp only [Function.update_self]
      norm_num [heq, Set.projIcc]
    exact (hF _ _ hbF).trans (hG _ _ hbG).symm
  · exact F.continuous.comp (continuous_fst.prodMk
      (continuous_snd.update i (continuous_projIcc.comp
        (continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))))))
  · exact G.continuous.comp (continuous_fst.prodMk
      (continuous_snd.update i (continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))).sub
          continuous_const))))


theorem cubeConcatValue_eq_transAt (n : ℕ) (i : Fin (n + 1))
    (F G : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (t : unitInterval) (a : X) (Γ Δ : GenLoop (Fin (n + 1)) X a)
    (hF : ∀ v, F (t, v) = Γ v) (hG : ∀ v, G (t, v) = Δ v)
    (v : Fin (n + 1) → unitInterval) :
    cubeConcatValue n i F G (t, v) = GenLoop.transAt i Γ Δ v := by
  simp only [cubeConcatValue, GenLoop.transAt, GenLoop.coe_copy]
  split_ifs
  · exact hF _
  · exact hG _



theorem cubeConcatValue_boundary (n : ℕ) (i : Fin (n + 1)) (p : Path x y)
    (F G : C(unitInterval × (Fin (n + 1) → unitInterval), X))
    (hF : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t)
    (hG : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → G (t, v) = p t)
    (t : unitInterval) (v : Fin (n + 1) → unitInterval) (hv : v ∈ Cube.boundary (Fin (n + 1))) :
    cubeConcatValue n i F G (t, v) = p t := by
  let Γ : GenLoop (Fin (n + 1)) X (p t) :=
    ⟨⟨fun w => F (t, w), F.continuous.comp (continuous_const.prodMk continuous_id)⟩, hF t⟩
  let Δ : GenLoop (Fin (n + 1)) X (p t) :=
    ⟨⟨fun w => G (t, w), G.continuous.comp (continuous_const.prodMk continuous_id)⟩, hG t⟩
  rw [cubeConcatValue_eq_transAt n i F G t (p t) Γ Δ (fun _ => rfl) (fun _ => rfl)]
  exact GenLoop.boundary _ v hv

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/CubeConcatenation.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/TransportContinuity.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y : X}



theorem continuous_genLoopTransport (n : ℕ) :
    Continuous (fun z : Path x y × GenLoop (Fin (n + 1)) X x => genLoopTransport n z.1 z.2) := by
  apply Continuous.subtype_mk
  apply continuous_of_continuous_uncurry
  change Continuous (fun z : (Path x y × GenLoop (Fin (n + 1)) X x) ×
    (Fin (n + 1) → unitInterval) => cubePathExtension n z.1.1 z.1.2 (1, z.2))
  have h : Continuous (fun z : (Path x y × GenLoop (Fin (n + 1)) X x) ×
      (Fin (n + 1) → unitInterval) => (z.1, ((1 : unitInterval), z.2))) :=
    continuous_fst.prodMk (continuous_const.prodMk continuous_snd)
  have hc := (continuous_cubePathExtension_joint (X := X) (x := x) (y := y) n).comp h
  exact hc


theorem genLoopTransport_homotopic (n : ℕ) (p : Path x y)
    {Γ Δ : GenLoop (Fin (n + 1)) X x} (h : GenLoop.Homotopic Γ Δ) :
    GenLoop.Homotopic (genLoopTransport n p Γ) (genLoopTransport n p Δ) := by
  apply (genLoop_homotopic_iff_joined _ _).mpr
  exact ((genLoop_homotopic_iff_joined Γ Δ).mp h).map
    ((continuous_genLoopTransport n).comp (continuous_const.prodMk continuous_id))



theorem genLoopTransport_path_homotopic (n : ℕ) {p q : Path x y}
    (h : p.Homotopic q) (Γ : GenLoop (Fin (n + 1)) X x) :
    GenLoop.Homotopic (genLoopTransport n p Γ) (genLoopTransport n q Γ) := by
  obtain ⟨H⟩ := h
  let P : Path p q :=
    ⟨⟨H.eval, Path.continuous_uncurry_iff.mp H.continuous⟩, H.eval_zero, H.eval_one⟩
  have hj : Joined p q := ⟨P⟩
  exact (genLoop_homotopic_iff_joined _ _).mpr
    (hj.map ((continuous_genLoopTransport n).comp (continuous_id.prodMk continuous_const)))


theorem genLoopTransport_natural (n : ℕ) (f : C(X, Y)) (p : Path x y)
    (Γ : GenLoop (Fin (n + 1)) X x) :
    genLoopTransport n (p.map f.continuous) (genLoopPostcompose f x Γ) =
      genLoopPostcompose f y (genLoopTransport n p Γ) := by
  ext v
  change cubePathExtension n (p.map f.continuous) (genLoopPostcompose f x Γ) (1, v) =
    f (cubePathExtension n p Γ (1, v))
  unfold cubePathExtension
  split_ifs <;> rfl

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/TransportContinuity.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/BasepointTransport.lean ======
section









noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x y z : X}


def homotopyGroupTransport (n : ℕ) (p : Path x y) :
    HomotopyGroup (Fin (n + 1)) X x → HomotopyGroup (Fin (n + 1)) X y :=
  Quotient.map (genLoopTransport n p) (fun _ _ h => genLoopTransport_homotopic n p h)


theorem homotopyGroupTransport_refl (n : ℕ) (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n (Path.refl x) a = a := by
  induction a using Quotient.inductionOn with
  | h Γ => exact Quotient.sound (genLoopTransport_refl_homotopic n Γ)


theorem homotopyGroupTransport_trans (n : ℕ) (p : Path x y) (q : Path y z)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n q (homotopyGroupTransport n p a) =
      homotopyGroupTransport n (p.trans q) a := by
  induction a using Quotient.inductionOn with
  | h Γ => exact Quotient.sound (genLoopTransport_trans_homotopic n p q Γ)


theorem homotopyGroupTransport_path_homotopic (n : ℕ) {p q : Path x y}
    (h : p.Homotopic q) (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n p a = homotopyGroupTransport n q a := by
  induction a using Quotient.inductionOn with
  | h Γ => exact Quotient.sound (genLoopTransport_path_homotopic n h Γ)


theorem homotopyGroupTransport_symm (n : ℕ) (p : Path x y)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n p.symm (homotopyGroupTransport n p a) = a := by
  rw [homotopyGroupTransport_trans,
    homotopyGroupTransport_path_homotopic n (Path.Homotopic.trans_symm p), homotopyGroupTransport_refl]



def homotopyGroupBasepointEquiv (n : ℕ) (p : Path x y) :
    HomotopyGroup (Fin (n + 1)) X x ≃ HomotopyGroup (Fin (n + 1)) X y where
  toFun := homotopyGroupTransport n p
  invFun := homotopyGroupTransport n p.symm
  left_inv := homotopyGroupTransport_symm n p
  right_inv a := by
    simpa only [Path.symm_symm] using homotopyGroupTransport_symm n p.symm a


theorem homotopyGroupTransport_natural (n : ℕ) (f : C(X, Y)) (p : Path x y)
    (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n (p.map f.continuous) (homotopyGroupMap f x a) =
      homotopyGroupMap f y (homotopyGroupTransport n p a) := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    exact congrArg (fun r : GenLoop (Fin (n + 1)) Y (f y) =>
      (⟦r⟧ : HomotopyGroup (Fin (n + 1)) Y (f y))) (genLoopTransport_natural n f p Γ)



theorem homotopyGroupTransport_path_independent [SimplyConnectedSpace X]
    (n : ℕ) (p q : Path x y) (a : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n p a = homotopyGroupTransport n q a :=
  homotopyGroupTransport_path_homotopic n (SimplyConnectedSpace.paths_homotopic p q) a


theorem homotopyGroup_subsingleton_of_path (n : ℕ) (p : Path x y)
    [Subsingleton (HomotopyGroup (Fin (n + 1)) X x)] :
    Subsingleton (HomotopyGroup (Fin (n + 1)) X y) :=
  (homotopyGroupBasepointEquiv n p).surjective.subsingleton

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BasepointTransport.lean ======

-- ====== begin DifferentialGeometry/Topology/Homotopy/BasepointGroup.lean ======
section




noncomputable section

open Set Function ContinuousMap
open scoped Topology

namespace DifferentialGeometry.Topology

variable {X : Type*} [TopologicalSpace X] {x y : X}



theorem genLoopTransport_transAt_homotopic (n : ℕ) (i : Fin (n + 1)) (p : Path x y)
    (Γ Δ : GenLoop (Fin (n + 1)) X x) :
    GenLoop.Homotopic (GenLoop.transAt i (genLoopTransport n p Γ) (genLoopTransport n p Δ))
      (genLoopTransport n p (GenLoop.transAt i Γ Δ)) := by
  let F := (cubePathHomotopy n p Γ).toContinuousMap
  let G := (cubePathHomotopy n p Δ).toContinuousMap
  have hF : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → F (t, v) = p t :=
    cubePathHomotopy_boundary n p Γ
  have hG : ∀ t v, v ∈ Cube.boundary (Fin (n + 1)) → G (t, v) = p t :=
    cubePathHomotopy_boundary n p Δ
  let H : C(unitInterval × (Fin (n + 1) → unitInterval), X) :=
    ⟨cubeConcatValue n i F G, continuous_cubeConcatValue n i p F G hF hG⟩
  apply genLoopTransport_extension_unique n p (GenLoop.transAt i Γ Δ) _ H
  · intro v
    exact cubeConcatValue_eq_transAt n i F G 0 x Γ Δ
      (cubePathExtension_zero n p Γ) (cubePathExtension_zero n p Δ) v
  · intro v
    exact cubeConcatValue_eq_transAt n i F G 1 y (genLoopTransport n p Γ) (genLoopTransport n p Δ)
      (fun _ => rfl) (fun _ => rfl) v
  · exact cubeConcatValue_boundary n i p F G hF hG


theorem homotopyGroupTransport_mul (n : ℕ) (p : Path x y)
    (a b : HomotopyGroup (Fin (n + 1)) X x) :
    homotopyGroupTransport n p (a * b) = homotopyGroupTransport n p a * homotopyGroupTransport n p b := by
  induction a using Quotient.inductionOn with
  | h Γ =>
    induction b using Quotient.inductionOn with
    | h Δ =>
      have hmul := congrArg (homotopyGroupTransport n p)
        (HomotopyGroup.mul_spec (i := (0 : Fin (n + 1))) (p := Γ) (q := Δ))
      refine hmul.trans ?_
      have hc :
          (⟦genLoopTransport n p (GenLoop.transAt 0 Δ Γ)⟧ :
            HomotopyGroup (Fin (n + 1)) X y) =
          ⟦GenLoop.transAt 0 (genLoopTransport n p Δ) (genLoopTransport n p Γ)⟧ :=
        Quotient.sound (genLoopTransport_transAt_homotopic n 0 p Δ Γ).symm
      exact hc.trans (HomotopyGroup.mul_spec (i := (0 : Fin (n + 1)))
        (p := genLoopTransport n p Γ) (q := genLoopTransport n p Δ)).symm



def homotopyGroupBasepointMulEquiv (n : ℕ) (p : Path x y) :
    HomotopyGroup (Fin (n + 1)) X x ≃* HomotopyGroup (Fin (n + 1)) X y where
  toEquiv := homotopyGroupBasepointEquiv n p
  map_mul' := homotopyGroupTransport_mul n p

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/Homotopy/BasepointGroup.lean ======
