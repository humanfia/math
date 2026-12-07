import Submission.BrauerComposition

namespace Submission

noncomputable section

theorem trace_eq_trace_restrict_add_trace_quotient
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (W : Submodule K V) [Module.Free K W]
    [Module.Finite K W] [Module.Free K (V ⧸ W)]
    (f : Module.End K V) (hf : W ≤ W.comap f) :
    LinearMap.trace K V f =
      LinearMap.trace K W (f.restrict hf) +
        LinearMap.trace K (V ⧸ W) (W.mapQ W f hf) := by
  let m := Module.Free.ChooseBasisIndex K W
  let bW : Module.Basis m K W := Module.Free.chooseBasis K W
  let n := Module.Free.ChooseBasisIndex K (V ⧸ W)
  let bQ : Module.Basis n K (V ⧸ W) := Module.Free.chooseBasis K (V ⧸ W)
  let b := Module.Basis.sumQuot bW bQ
  let A : Matrix m m K := LinearMap.toMatrix bW bW (f.restrict hf)
  let B : Matrix m n K := Matrix.of fun i j ↦
    (b.repr (f (b (Sum.inr j)))) (Sum.inl i)
  let D : Matrix n n K := LinearMap.toMatrix bQ bQ (W.mapQ W f hf)
  have hmatrix : LinearMap.toMatrix b b f = Matrix.fromBlocks A B 0 D := by
    ext u v
    cases u with
    | inl i =>
        cases v with
        | inl j =>
            simp only [b, Module.Basis.sumQuot_inl,
              Matrix.fromBlocks_apply₁₁, A, LinearMap.toMatrix_apply]
            apply Module.Basis.sumQuot_repr_inl_of_mem
        | inr j =>
            simp [b, LinearMap.toMatrix_apply, Matrix.fromBlocks_apply₁₂, B]
    | inr i =>
        cases v with
        | inl j =>
            suffices W.mkQ (f (bW j)) = 0 by
              simp [LinearMap.toMatrix_apply, b, this]
            rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
            exact hf (Submodule.coe_mem (bW j))
        | inr j =>
            simp only [LinearMap.toMatrix_apply, Module.Basis.sumQuot_repr_inr,
              Matrix.fromBlocks_apply₂₂, b, D]
            rw [← Module.Basis.sumQuot_inr bW bQ j, W.mapQ_apply]
            simp
  rw [LinearMap.trace_eq_matrix_trace K b,
    LinearMap.trace_eq_matrix_trace K bW,
    LinearMap.trace_eq_matrix_trace K bQ, hmatrix]
  simp [Matrix.trace, A, D, Fintype.sum_sum_type]

end

end Submission
