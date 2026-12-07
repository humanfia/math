import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.EdgeWeights
import Submission.Obl.Piccirillo__inscribedPolygonRoundings.Ambient
import Submission.Lib.OrientedPolygonMoves

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

open LeanEval.KnotTheory Set Function AffineMap Filter
open Submission.Lib.PolygonalMoves Submission.Lib.PolygonMotion
open Submission.Lib.OrientedPolygonMoves
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures (Vtx FrameBox cycleNext locations box_at coord)
open Submission.Obl.Piccirillo__inscribedPolygonRoundings (ambient_displacement)
open scoped Topology NNReal Fin.CommRing

noncomputable section

variable {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- One compactly supported PL homeomorphism with a prescribed linear clock on every edge. -/
def EdgeTransport (X Y : Vtx m → R3) : Prop :=
  ∃ f : R3 ≃ₜ R3, FinitePL f ∧ ∀ e (u : ℝ), u ∈ Icc 0 1 →
    f (lineMap (X e) (X (cycleNext e)) u) = lineMap (Y e) (Y (cycleNext e)) u

private theorem EdgeTransport.symm {X Y : Vtx m → R3} (h : EdgeTransport X Y) : EdgeTransport Y X := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f.symm,finitePL_symm hf, fun e u hu => f.injective (by rw [f.apply_symm_apply, h e u hu])⟩

private theorem EdgeTransport.trans {X Y Z : Vtx m → R3} (h : EdgeTransport X Y)
    (k : EdgeTransport Y Z) : EdgeTransport X Z := by
  obtain ⟨f,hf,h⟩ := h
  obtain ⟨g,hg,k⟩ := k
  exact ⟨f.trans g, finitePL_trans hf hg, fun e u hu => (congrArg g (h e u hu)).trans (k e u hu)⟩

private theorem weight_sum_lipschitz {V : Type*} [Fintype V] {w : V → R3 → ℝ} (D : V → R3)
    {C : V → ℝ≥0} (hC : ∀ i, LipschitzWith (C i) (w i)) :
    LipschitzWith (∑ i, C i * ‖D i‖₊) (fun x => ∑ i, w i x • D i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  refine (dist_sum_sum_le _ _ _).trans ?_
  rw [NNReal.coe_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [dist_eq_norm, ← sub_smul, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((hC i).dist_le_mul x y) (norm_nonneg _)

private theorem local_edge_transport [Fintype ι] (B : FrameBox m) (X : Vtx m → R3) (hX : ∀ i, X i ∈ B.U i) :
    ∀ᶠ Y in 𝓝 X, EdgeTransport X Y := by
  classical
  cases isEmpty_or_nonempty (Vtx m) with
  | inl h => exact Eventually.of_forall (fun _ => ⟨Homeomorph.refl _,finitePL_refl,fun e => isEmptyElim e⟩)
  | inr h =>
    let δ (i j : Vtx m) : ℝ := if i = j then 1 else 0
    have hv (i j) : δ i j ∈ Icc (0:ℝ) 1 := by by_cases e : i = j <;> simp [δ,e]
    choose w K C hp hc hfix hC he using fun i => edgeWeight B X hX (hv i)
    let size (Y : Vtx m → R3) : ℝ≥0 := ∑ i, C i * ‖Y i - X i‖₊
    have hsize : Continuous size := by unfold size; fun_prop
    have hnear : ∀ᶠ Y in 𝓝 X, size Y < (1/2:ℝ≥0) :=
      hsize.continuousAt.eventually_lt continuousAt_const (by simp [size])
    filter_upwards [hnear] with Y hY
    let D (i : Vtx m) := Y i - X i
    let v (x : R3) := ∑ i, w i x • D i
    obtain ⟨H,hH⟩ := ambient_displacement v ((weight_sum_lipschitz D hC).weaken hY.le)
    let f : R3 ≃ₜ R3 := ⟨⟨H.H 1,H.Hinv 1,H.inv_left 1,H.inv_right 1⟩,
      H.continuous.comp (continuous_const.prodMk continuous_id),
      H.continuous_inv.comp (continuous_const.prodMk continuous_id)⟩
    have hf (x : R3) : f x = x + v x := by change H.H 1 x = _; simpa using hH 1 x
    have hpieces : HasPieces v := HasPieces.sum Finset.univ (fun i _ =>
      (hp i).postcomp (LinearMap.toSpanSingleton ℝ R3 (D i)).toAffineMap)
    have hpl : FinitePL f := by
      apply finitePL_of_pieces (f := f) _ (isCompact_iUnion hc)
      · intro x hx
        rw [hf]
        change x + ∑ i, w i x • D i = x
        simp [show ∀ i, w i x = 0 from fun i => hfix i (fun hk => hx (mem_iUnion.mpr ⟨i,hk⟩))]
      · have hfun : (f : R3 → R3) = fun x => x + v x := funext hf
        rw [hfun]
        exact (pieces_affine (AffineMap.id ℝ R3)).add hpieces
    refine ⟨f,hpl,fun e u hu => ?_⟩
    rw [hf]
    change _ + ∑ i, w i _ • D i = _
    simp_rw [he _ _ _ hu]
    simp only [lineMap_apply_module, smul_eq_mul, add_smul, mul_smul,
      Finset.sum_add_distrib, ← Finset.smul_sum]
    simp [δ, ite_smul]
    simp only [D, smul_sub]
    abel

/-- Extend a continuous path of vertex positions of disjoint simple polygons.
The same affine parameter on each edge is preserved by the endpoint map. -/
theorem edgeTransport_of_vertex_motion [Fintype ι] {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (P : T → ι → PLKnot) (hlen : ∀ t i, (P t i).vertices.length = m i)
    (hs : ∀ t i, (P t i).IsSimple) (hd : ∀ t i j, i ≠ j → Disjoint (P t i).image (P t j).image)
    (hcont : ∀ k : Vtx m, Continuous (fun t => locations (P t) k)) (s t : T) :
    EdgeTransport (locations (m := m) (P s)) (locations (m := m) (P t)) := by
  let X (a : T) := locations (m := m) (P a)
  have hx : Continuous X := continuous_pi hcont
  apply PreconnectedSpace.induction₂' (fun a b => EdgeTransport (X a) (X b)) _ ⟨fun _ _ _ => EdgeTransport.trans⟩
  intro a
  obtain ⟨B,hB⟩ := box_at (P a) (hlen a) (hs a) (hd a)
  filter_upwards [hx.continuousAt (local_edge_transport B (X a) hB)] with b hb
  exact ⟨hb,hb.symm⟩

private theorem curve_eq_edge {Q : PLKnot} {n : ℕ} [NeZero n] (h : Q.vertices.length = n) (t : ℝ) :
    plCurve Q.vertices t = lineMap (coord Q (⌊t⌋ : Fin n)) (coord Q ((⌊t⌋ : Fin n)+1)) (Int.fract t) := by
  have hv (k : ℤ) : vertex Q k = coord Q (k : Fin n) := by
    simp only [vertex, coord, h, Fin.val_intCast]
  rw [pl_floor,edgeVelocity,hv,hv]
  simp only [Int.cast_add, Int.cast_one, lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]

theorem EdgeTransport.loop {P Q : ι → PLKnot} (hP : ∀ i, (P i).vertices.length = m i)
    (hQ : ∀ i, (Q i).vertices.length = m i)
    (h : EdgeTransport (locations (m := m) P) (locations (m := m) Q)) :
    ∃ f : R3 ≃ₜ R3, FinitePL f ∧ ∀ i t, f (loop (P i) t) = loop (Q i) t := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,fun i t => ?_⟩
  change f (plCurve (P i).vertices (t * (P i).vertices.length)) = plCurve (Q i).vertices (t * (Q i).vertices.length)
  rw [hP i,hQ i,curve_eq_edge (hP i),curve_eq_edge (hQ i)]
  exact he ⟨i, _⟩ _ ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩

end

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
