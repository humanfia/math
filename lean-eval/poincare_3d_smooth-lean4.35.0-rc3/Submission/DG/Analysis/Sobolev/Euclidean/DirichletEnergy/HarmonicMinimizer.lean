-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/WeakGradient.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Vector.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Affine.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Existence.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/EulerLagrange.lean, DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/HarmonicMinimizer.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Sobolev.Euclidean.ZeroBoundaryGraph
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Submission.DG.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Order.IsLUB
import Submission.DG.Analysis.Sobolev.Euclidean.DirichletEnergy.WeakLowerSemicontinuity
import Submission.DG.Analysis.Sobolev.Euclidean.Poincare
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/WeakGradient.lean ======
section


noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

omit [NeZero d] in
private theorem gradLpOfWitness_eq_of_hasWeakPartialDeriv (hΩ : IsOpen Ω)
    {v : E → ℝ} (hv : DeGiorgi.MemW1pWitness 2 v Ω) {G : Y}
    (hG : ∀ i, DeGiorgi.HasWeakPartialDeriv i (fun x => G x i) v Ω) :
    G = DeGiorgi.gradLpOfWitness hv := by
  have hcoord (i : Fin d) : (fun x => G x i) =ᵐ[volume.restrict Ω]
      (fun x => hv.weakGrad x i) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (hG i) (hv.isWeakGrad i)
      (((Lp.memLp G).eval_piLp i).locallyIntegrable (by norm_num))
      ((hv.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, hv.weakGrad_memLp.coeFn_toLp] with x hx hg
  change G x = hv.weakGrad_memLp.toLp hv.weakGrad x
  rw [hg]
  exact PiLp.ext hx

private theorem exists_subseq_tendsto_inner_gradient (hΩ : IsOpen Ω)
    {f : ℕ → E → ℝ} {v : E → ℝ}
    (hf : ∀ n, DeGiorgi.MemW01p 2 (f n) Ω)
    (hv : DeGiorgi.MemW1pWitness 2 v Ω) {C : ℝ}
    (hbound : ∀ n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf n).2)‖ ≤ C)
    (hlim : Tendsto (fun n => eLpNorm (fun x => f n x - v x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness hv) z)) := by
  obtain ⟨_, σ, G, hσ, _, hw, hG⟩ :=
    exists_weakly_convergent_gradients_of_tendsto_L2 hΩ hf hv.memLp hbound hlim
  rw [gradLpOfWitness_eq_of_hasWeakPartialDeriv hΩ hv hG] at hw
  exact ⟨σ, hσ, hw⟩

private theorem exists_subseq_tendsto_inner_gradients_finset
    {ι : Type*} (s : Finset ι) (hΩ : IsOpen Ω)
    (f : ι → ℕ → E → ℝ) (v : ι → E → ℝ)
    (hf : ∀ i n, DeGiorgi.MemW01p 2 (f i n) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (v i) Ω) (C : ι → ℝ)
    (hbound : ∀ i n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf i n).2)‖ ≤ C i)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun x => f i n x - v i x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i ∈ s, ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf i (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨σ, hσ, hσlim⟩ := ih
    obtain ⟨τ, hτ, hτlim⟩ := exists_subseq_tendsto_inner_gradient hΩ
      (fun n => hf i (σ n)) (hv i) (fun n => hbound i (σ n))
      ((hlim i).comp hσ.tendsto_atTop)
    refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
    intro j hj z
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hτlim z
    · exact (hσlim j hj z).comp hτ.tendsto_atTop

theorem exists_subseq_tendsto_inner_gradients
    {ι : Type*} [Finite ι] (hΩ : IsOpen Ω)
    (f : ι → ℕ → E → ℝ) (v : ι → E → ℝ)
    (hf : ∀ i n, DeGiorgi.MemW01p 2 (f i n) Ω)
    (hv : ∀ i, DeGiorgi.MemW1pWitness 2 (v i) Ω) (C : ι → ℝ)
    (hbound : ∀ i n, ‖DeGiorgi.gradLpOfWitness (Classical.choose (hf i n).2)‖ ≤ C i)
    (hlim : ∀ i, Tendsto (fun n => eLpNorm (fun x => f i n x - v i x) 2
      (volume.restrict Ω)) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ i, ∀ z : Y,
      Tendsto (fun n => inner ℝ (DeGiorgi.gradLpOfWitness
        (Classical.choose (hf i (σ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (hv i)) z)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨σ, hσ, hlim⟩ := exists_subseq_tendsto_inner_gradients_finset Finset.univ
    hΩ f v hf hv C hbound hlim
  exact ⟨σ, hσ, fun i => hlim i (Finset.mem_univ i)⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/WeakGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Vector.lean ======
section


noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

private theorem rellich_kondrachov_W01p_seq_finset
    {ι : Type*} (s : Finset ι)
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i ∈ s,
      ∃ v : EuclideanSpace ℝ (Fin d) → ℝ, MemLp v p (volume.restrict Ω) ∧
        Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v x) p
          (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨φ, hφ, hconv⟩ := ih
    obtain ⟨ψ, hψ, v, hv, hlim⟩ := rellich_kondrachov_W01p_seq
      (d := d) (Ω := Ω) (p := p) (u := fun n => u i (φ n)) (R := R i)
      hΩ_open hΩ_bdd hp_one hp_top (fun n => hu_mem i (φ n))
      (fun n => hu_bdd_fun i (φ n)) (fun n => hu_bdd_grad i (φ n))
    refine ⟨φ ∘ ψ, hφ.comp hψ, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨v, hv, hlim⟩
    · obtain ⟨w, hw, hwlim⟩ := hconv j hj
      exact ⟨w, hw, hwlim.comp hψ.tendsto_atTop⟩

theorem rellich_kondrachov_W01p_seq_coordinates
    {ι : Type*} [Finite ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (u i n) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (u i n) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : ι → EuclideanSpace ℝ (Fin d) → ℝ), StrictMono φ ∧
      (∀ i, MemLp (v i) p (volume.restrict Ω)) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v i x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨φ, hφ, h⟩ := rellich_kondrachov_W01p_seq_finset Finset.univ
    hΩ_open hΩ_bdd hp_one hp_top u hu_mem R hu_bdd_fun hu_bdd_grad
  choose v hv ht using fun i => h i (Finset.mem_univ i)
  exact ⟨φ, v, hφ, hv, ht⟩

private theorem euclidean_norm_le_sum_norm {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) : ‖v‖ ≤ ∑ i, ‖v i‖ := by
  classical
  have hsum : (∑ i, EuclideanSpace.single i (v i)) = v := by
    ext j
    simp
  calc
    ‖v‖ = ‖∑ i, EuclideanSpace.single i (v i)‖ := by rw [hsum]
    _ ≤ ∑ i, ‖EuclideanSpace.single i (v i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖v i‖ := by simp only [PiLp.norm_single]

theorem rellich_kondrachov_W01p_seq_euclidean
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (fun x => u n x i) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (fun x => u n x i) p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι), StrictMono φ ∧
      MemLp v p (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) p
        (volume.restrict Ω)) atTop (𝓝 0) := by
  classical
  obtain ⟨φ, w, hφ, hw, ht⟩ := rellich_kondrachov_W01p_seq_coordinates
    hΩ_open hΩ_bdd hp_one hp_top (fun i n x => u n x i) hu_mem R hu_bdd_fun hu_bdd_grad
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => w i x)
  have hv : MemLp v p (volume.restrict Ω) := MemLp.of_eval_piLp hw
  refine ⟨φ, v, hφ, hv, ?_⟩
  have hbound (n : ℕ) : eLpNorm (fun x => u (φ n) x - v x) p (volume.restrict Ω) ≤
      ∑ i, eLpNorm (fun x => u (φ n) x i - w i x) p (volume.restrict Ω) := by
    have hu : MemLp (u (φ n)) p (volume.restrict Ω) :=
      MemLp.of_eval_piLp (fun i => (hu_mem i (φ n)).1.1)
    have hdiff (i : ι) : AEStronglyMeasurable
        (fun x => u (φ n) x i - w i x) (volume.restrict Ω) :=
      (((hu_mem i (φ n)).1.1).sub (hw i)).aestronglyMeasurable
    calc
      eLpNorm (fun x => u (φ n) x - v x) p (volume.restrict Ω) ≤
          eLpNorm (∑ i, fun x => ‖u (φ n) x i - w i x‖) p (volume.restrict Ω) := by
        apply eLpNorm_mono_real (hu.sub hv).aestronglyMeasurable
        intro x
        simpa only [Finset.sum_apply, Pi.sub_apply, PiLp.sub_apply, v, PiLp.toLp_apply] using
          euclidean_norm_le_sum_norm (u (φ n) x - v x)
      _ ≤ ∑ i, eLpNorm (fun x => ‖u (φ n) x i - w i x‖) p (volume.restrict Ω) :=
        eLpNorm_sum_le hp_one
      _ = _ := by simp only [eLpNorm_norm _ (hdiff _)]
  have hsum : Tendsto (fun n => ∑ i, eLpNorm (fun x => u (φ n) x i - w i x) p
      (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) hbound

end DifferentialGeometry.Analysis.Sobolev
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Vector.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Affine.lean ======
section


noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

theorem rellich_kondrachov_W01p_sub_seq_euclidean_closed_image
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hb : MemLp b p (volume.restrict Ω))
    (hu_mem : ∀ i n, DeGiorgi.MemW01p p (fun x => u n x i - b x i) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (fun x => u n x i - b x i) p
      (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        p (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (huK : ∀ n, ∀ᵐ x ∂volume.restrict Ω, u n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι),
      StrictMono φ ∧ MemLp v p (volume.restrict Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) p
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))) ∧
      ∀ᵐ x ∂volume.restrict Ω, v x ∈ K := by
  classical
  obtain ⟨φ, w, hφ, hw, hlim⟩ := rellich_kondrachov_W01p_seq_euclidean
    hΩ_open hΩ_bdd hp_one hp_top (fun n x => u n x - b x)
    hu_mem R hu_bdd_fun hu_bdd_grad
  let v := fun x => w x + b x
  have hv : MemLp v p (volume.restrict Ω) := hw.add hb
  have hlimv : Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) p
      (volume.restrict Ω)) atTop (𝓝 0) := by
    have heq (n : ℕ) : (fun x => u (φ n) x - b x - w x) =
        (fun x => u (φ n) x - v x) := by
      funext x
      dsimp only [v]
      abel
    simpa only [heq] using hlim
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hp_one))
    hlimv
  obtain ⟨ψ, hψ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, v, hφ.comp hψ, hv, hlimv.comp hψ.tendsto_atTop, hae, ?_⟩
  filter_upwards [hae, ae_all_iff.mpr huK] with x hx hKx
  exact hK.mem_of_tendsto hx (Eventually.of_forall fun n => hKx (φ (ψ n)))

end DifferentialGeometry.Analysis.Sobolev

end

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

variable {d : ℕ} [NeZero d]

theorem rellich_kondrachov_H01_sub_seq_euclidean_closed_image
    {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hb : MemLp b 2 (volume.restrict Ω))
    (hu_mem : ∀ i n, DeGiorgi.MemW01p 2 (fun x => u n x i - b x i) Ω)
    (R : ι → ℝ)
    (hu_bdd_fun : ∀ i n, eLpNorm (fun x => u n x i - b x i) 2
      (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    (hu_bdd_grad : ∀ i n, ∑ j : Fin d,
      eLpNorm (fun x => (Classical.choose (hu_mem i n).2).weakGrad x j)
        2 (volume.restrict Ω) ≤ ENNReal.ofReal (R i))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (huK : ∀ n, ∀ᵐ x ∂volume.restrict Ω, u n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι),
      StrictMono φ ∧ MemLp v 2 (volume.restrict Ω) ∧
      (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict Ω, Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))) ∧
      ∀ᵐ x ∂volume.restrict Ω, v x ∈ K := by
  obtain ⟨φ, v, hφ, hv, hlim, hae, hvK⟩ :=
    rellich_kondrachov_W01p_sub_seq_euclidean_closed_image hΩ_open hΩ_bdd
      (by norm_num) (by norm_num) u b hb hu_mem R hu_bdd_fun hu_bdd_grad hK huK
  refine ⟨φ, v, hφ, hv, ?_, hlim, hae, hvK⟩
  exact Euclidean.memW01p_sub_of_tendsto_L2 hΩ_open hb hv
    (fun i n => hu_mem i (φ n)) (fun i => ENNReal.ofReal (R i))
    (fun _ => ENNReal.ofReal_ne_top) (fun i n => hu_bdd_grad i (φ n)) hlim

end DifferentialGeometry.Analysis.Sobolev

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/Embedding/Rellich/Affine.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Existence.lean ======
section


noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

omit [NeZero d] in
private def affineWitness {u b : E → ℝ}
    (hb : DeGiorgi.MemW1pWitness 2 b Ω)
    (hd : DeGiorgi.MemW1pWitness 2 (fun x => u x - b x) Ω) :
    DeGiorgi.MemW1pWitness 2 u Ω where
  memLp := by
    convert hd.memLp.add hb.memLp using 1
    funext x
    exact (sub_add_cancel (u x) (b x)).symm
  weakGrad := (hd.add hb).weakGrad
  weakGrad_component_memLp := (hd.add hb).weakGrad_component_memLp
  isWeakGrad := by simpa only [sub_add_cancel] using (hd.add hb).isWeakGrad

omit [NeZero d] in
private theorem gradLpOfWitness_eq (hΩ : IsOpen Ω)
    {u : E → ℝ} (h₁ h₂ : DeGiorgi.MemW1pWitness 2 u Ω) :
    DeGiorgi.gradLpOfWitness h₁ = DeGiorgi.gradLpOfWitness h₂ := by
  have hcoord (i : Fin d) : (fun x => h₁.weakGrad x i) =ᵐ[volume.restrict Ω]
      (fun x => h₂.weakGrad x i) :=
    DeGiorgi.HasWeakPartialDeriv.ae_eq hΩ (h₁.isWeakGrad i) (h₂.isWeakGrad i)
      ((h₁.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
      ((h₂.weakGrad_component_memLp i).locallyIntegrable (by norm_num))
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hcoord, h₁.weakGrad_memLp.coeFn_toLp,
    h₂.weakGrad_memLp.coeFn_toLp] with x hx h₁x h₂x
  change h₁.weakGrad_memLp.toLp h₁.weakGrad x = h₂.weakGrad_memLp.toLp h₂.weakGrad x
  rw [h₁x, h₂x]
  exact PiLp.ext hx

omit [NeZero d] in
private theorem gradient_coordinate_sum_le {u : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω) :
    (∑ j : Fin d, eLpNorm (fun x => hu.weakGrad x j) 2 (volume.restrict Ω)) ≤
      ENNReal.ofReal ((d : ℝ) * ‖DeGiorgi.gradLpOfWitness hu‖) := by
  have hnorm : eLpNorm hu.weakGrad 2 (volume.restrict Ω) =
      ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ := by
    rw [DeGiorgi.gradLpOfWitness, Lp.norm_toLp,
      ENNReal.ofReal_toReal hu.weakGrad_memLp.eLpNorm_lt_top.ne]
  have hcoord (j : Fin d) : eLpNorm (fun x => hu.weakGrad x j) 2 (volume.restrict Ω) ≤
      ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ := by
    rw [← hnorm]
    exact eLpNorm_mono_ae (hu.weakGrad_component_memLp j).aestronglyMeasurable
      (Eventually.of_forall fun x => PiLp.norm_apply_le _ j)
  calc
    _ ≤ ∑ _j : Fin d, ENNReal.ofReal ‖DeGiorgi.gradLpOfWitness hu‖ :=
      Finset.sum_le_sum fun j _ => hcoord j
    _ = ENNReal.ofReal (∑ _j : Fin d, ‖DeGiorgi.gradLpOfWitness hu‖) :=
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _).symm
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private theorem affine_energy_compactness
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    (u : ℕ → E → EuclideanSpace ℝ ι)
    (hu : ∀ i n, DeGiorgi.MemW01p 2 (fun x => u n x i - b x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (huK : ∀ n, ∀ᵐ x ∂volume.restrict Ω, u n x ∈ K)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, ∑ i, ‖DeGiorgi.gradLpOfWitness
      (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ^ 2 ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : E → EuclideanSpace ℝ ι)
      (hv : ∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω),
      StrictMono φ ∧ (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) ∧
      ∀ i (z : Y), Tendsto (fun n => inner ℝ
        (DeGiorgi.gradLpOfWitness (Classical.choose (hu i (φ n)).2)) z) atTop
        (𝓝 (inner ℝ (DeGiorgi.gradLpOfWitness (Classical.choose (hv i).2)) z)) := by
  classical
  let R (i : ι) := C + 1 + ‖DeGiorgi.gradLpOfWitness (hb i)‖
  have hgrad (i : ι) (n : ℕ) :
      ‖DeGiorgi.gradLpOfWitness (Classical.choose (hu i n).2)‖ ≤ R i := by
    have hsq : ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ^ 2 ≤ C :=
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb j) (Classical.choose (hu j n).2))‖)
        (Finset.mem_univ i)).trans (hbound n)
    have hnorm : ‖DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2))‖ ≤ C + 1 := by
      nlinarith [norm_nonneg (DeGiorgi.gradLpOfWitness
        (affineWitness (hb i) (Classical.choose (hu i n).2)))]
    have heq := gradLpOfWitness_eq_add_of_sub hΩ
      (affineWitness (hb i) (Classical.choose (hu i n).2)) (hb i)
      (Classical.choose (hu i n).2)
    have hsub : DeGiorgi.gradLpOfWitness (Classical.choose (hu i n).2) =
        DeGiorgi.gradLpOfWitness (affineWitness (hb i) (Classical.choose (hu i n).2)) -
          DeGiorgi.gradLpOfWitness (hb i) := by rw [heq, add_sub_cancel_right]
    rw [hsub]
    exact (norm_sub_le _ _).trans (add_le_add hnorm le_rfl)
  let S (i : ι) := P * R i + (d : ℝ) * R i
  have hR (i : ι) : 0 ≤ R i := by dsimp only [R]; positivity
  have hfun (i : ι) (n : ℕ) : eLpNorm (fun x => u n x i - b x i) 2
      (volume.restrict Ω) ≤ ENNReal.ofReal (S i) := by
    have hp := (hpoinc _ (hu i n)).trans (mul_le_mul_of_nonneg_left (hgrad i n) hP)
    rw [Lp.norm_toLp] at hp
    calc
      _ = ENNReal.ofReal (eLpNorm (fun x => u n x i - b x i) 2
          (volume.restrict Ω)).toReal :=
        (ENNReal.ofReal_toReal (hu i n).1.1.eLpNorm_lt_top.ne).symm
      _ ≤ ENNReal.ofReal (P * R i) := ENNReal.ofReal_le_ofReal hp
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hR i)))
  have hsum (i : ι) (n : ℕ) : (∑ j : Fin d, eLpNorm
      (fun x => (Classical.choose (hu i n).2).weakGrad x j) 2 (volume.restrict Ω)) ≤
      ENNReal.ofReal (S i) :=
    (gradient_coordinate_sum_le _).trans (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left (hgrad i n) (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (mul_nonneg hP (hR i)))))
  obtain ⟨φ, v, hφ, hvLp, hv, hlim, _, hvK⟩ :=
    Analysis.Sobolev.rellich_kondrachov_H01_sub_seq_euclidean_closed_image
      hΩ hΩb u b (MemLp.of_eval_piLp fun i => (hb i).memLp) hu S hfun hsum hK huK
  have hcoord (i : ι) : Tendsto (fun n => eLpNorm
      (fun x => (u (φ n) x i - b x i) - (v x i - b x i)) 2
      (volume.restrict Ω)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le)
    intro n
    apply eLpNorm_mono_ae
      (((hu i (φ n)).1.1.sub (hv i).1.1).aestronglyMeasurable)
    filter_upwards with x
    change ‖(u (φ n) x i - b x i) - (v x i - b x i)‖ ≤ ‖u (φ n) x - v x‖
    have heq : (u (φ n) x i - b x i) - (v x i - b x i) = (u (φ n) x - v x) i := by
      simp only [PiLp.sub_apply]
      ring
    rw [heq]
    exact PiLp.norm_apply_le _ i
  obtain ⟨σ, hσ, hweak⟩ := exists_subseq_tendsto_inner_gradients hΩ
    (fun i n x => u (φ n) x i - b x i) (fun i x => v x i - b x i)
    (fun i n => hu i (φ n)) (fun i => Classical.choose (hv i).2) R
    (fun i n => hgrad i (φ n)) hcoord
  exact ⟨φ ∘ σ, v, hv, hφ.comp hσ, hvK, hweak⟩

theorem exists_dirichlet_energy_minimizer_of_poincare
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ‖DeGiorgi.gradLpOfWitness (hu i)‖ ^ 2) ≤
              ∑ i, ‖DeGiorgi.gradLpOfWitness (hv i)‖ ^ 2 := by
  classical
  let A := {u : E → EuclideanSpace ℝ ι |
    (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K}
  let energy (u : A) : ℝ := ∑ i, ‖DeGiorgi.gradLpOfWitness
    (affineWitness (hb i) (Classical.choose (u.property.1 i).2))‖ ^ 2
  have hA : Nonempty A := by
    obtain ⟨u, hu, huK⟩ := hne
    exact ⟨u, hu, huK⟩
  have hEnonneg (u : A) : 0 ≤ energy u := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hEne : (range energy).Nonempty := Set.range_nonempty energy
  have hEbelow : BddBelow (range energy) := ⟨0, by rintro _ ⟨u, rfl⟩; exact hEnonneg u⟩
  obtain ⟨e, heanti, helim, hemem⟩ := exists_seq_tendsto_sInf hEne hEbelow
  choose u hue using hemem
  let maps (n : ℕ) : E → EuclideanSpace ℝ ι := u n
  let hu (i : ι) (n : ℕ) := (u n).property.1 i
  have hbound (n : ℕ) : energy (u n) ≤ e 0 := by rw [hue]; exact heanti (Nat.zero_le n)
  have he0 : 0 ≤ e 0 := (hue 0) ▸ hEnonneg (u 0)
  obtain ⟨φ, v, hv, hφ, hvK, hweak⟩ := affine_energy_compactness hΩ hΩb hb hP hpoinc
    maps hu hK (fun n => (u n).property.2) he0 hbound
  let hvm (i : ι) := affineWitness (hb i) (Classical.choose (hv i).2)
  have hlsc := sum_norm_gradLpOfWitness_sq_le_liminf_of_weak_sub hΩ
    (fun i n => affineWitness (hb i) (Classical.choose (hu i (φ n)).2))
    hvm hb (fun i n => Classical.choose (hu i (φ n)).2)
    (fun i => Classical.choose (hv i).2) (fun n => hbound (φ n)) hweak
  have henergy : Tendsto (fun n => energy (u (φ n))) atTop (𝓝 (sInf (range energy))) := by
    have heq : (fun n => energy (u (φ n))) = (fun n => e (φ n)) := by
      funext n
      exact hue (φ n)
    rw [heq]
    exact helim.comp hφ.tendsto_atTop
  have hmin : (∑ i, ‖DeGiorgi.gradLpOfWitness (hvm i)‖ ^ 2) ≤ sInf (range energy) := by
    exact hlsc.trans_eq henergy.liminf_eq
  refine ⟨v, hv, hvK, hvm, ?_⟩
  intro w hw hwK hwm
  let wa : A := ⟨w, hw, hwK⟩
  have hwa : sInf (range energy) ≤ energy wa := csInf_le hEbelow (mem_range_self wa)
  have heq : energy wa = ∑ i, ‖DeGiorgi.gradLpOfWitness (hwm i)‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [gradLpOfWitness_eq hΩ
      (affineWitness (hb i) (Classical.choose (wa.property.1 i).2)) (hwm i)]
  exact hmin.trans (hwa.trans_eq heq)

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_dirichlet_integral_minimizer_of_poincare
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω)
    {P : ℝ} (hP : 0 ≤ P)
    (hpoinc : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
  obtain ⟨u, hu0, huK, hu, hmin⟩ := exists_dirichlet_energy_minimizer_of_poincare
    hΩ hΩb (fun i => (hb i).someWitness) hP hpoinc hK hne
  refine ⟨u, hu0, huK, hu, ?_⟩
  intro v hv0 hvK hv
  simpa only [norm_gradLpOfWitness_sq_eq_integral] using hmin v hv0 hvK hv

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_dirichlet_integral_minimizer
    {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω)
    {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω)
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (hne : ∃ u : E → EuclideanSpace ℝ ι,
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∀ᵐ x ∂volume.restrict Ω, u x ∈ K) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      (∀ᵐ x ∂volume.restrict Ω, u x ∈ K) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        ∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          (∀ᵐ x ∂volume.restrict Ω, v x ∈ K) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨P, hP, hpc⟩ := exists_poincare_constant hd hΩ hΩb
  have hpc' : ∀ (f : E → ℝ) (hf : DeGiorgi.MemW01p 2 f Ω),
      ‖hf.1.1.toLp f‖ ≤ P * ‖DeGiorgi.gradLpOfWitness (Classical.choose hf.2)‖ := by
    intro f hf
    exact hpc hf (Classical.choose hf.2)
  exact exists_dirichlet_integral_minimizer_of_poincare hΩ hΩb
    (hb := hb) hP hpc' hK hne

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/Existence.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/EulerLagrange.lean ======
section


noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Y" => Lp E 2 (volume.restrict Ω)

omit [NeZero d] in
private theorem gradLpOfWitness_add_smul {u φ : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hφ : DeGiorgi.MemW1pWitness 2 φ Ω) (t : ℝ) :
    DeGiorgi.gradLpOfWitness (hu.add (hφ.smul t)) =
      DeGiorgi.gradLpOfWitness hu + t • DeGiorgi.gradLpOfWitness hφ := by
  apply Lp.ext
  filter_upwards [(hu.add (hφ.smul t)).weakGrad_memLp.coeFn_toLp,
    hu.weakGrad_memLp.coeFn_toLp, hφ.weakGrad_memLp.coeFn_toLp,
    Lp.coeFn_add (DeGiorgi.gradLpOfWitness hu) (t • DeGiorgi.gradLpOfWitness hφ),
    Lp.coeFn_smul t (DeGiorgi.gradLpOfWitness hφ)] with x hx hu0 hφ0 ha hs
  rw [ha]
  simp only [Pi.add_apply]
  rw [hs]
  simp only [Pi.smul_apply]
  change (hu.add (hφ.smul t)).weakGrad_memLp.toLp _ x =
    hu.weakGrad_memLp.toLp _ x + t • hφ.weakGrad_memLp.toLp _ x
  rw [hx, hu0, hφ0]
  rfl

omit [NeZero d] in
private theorem inner_eq_zero_of_norm_sq_min {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (U V : H)
    (hmin : ∀ t : ℝ, ‖U‖ ^ 2 ≤ ‖U + t • V‖ ^ 2) : inner ℝ U V = 0 := by
  let q (t : ℝ) := ‖U‖ ^ 2 + 2 * t * inner ℝ U V + t ^ 2 * ‖V‖ ^ 2
  have heq (t : ℝ) : ‖U + t • V‖ ^ 2 = q t := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs]
    dsimp only [q]
    nlinarith [sq_abs t]
  have hloc : IsLocalMin q 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [q, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
      using (hmin t).trans_eq (heq t)
  have hderiv : HasDerivAt q (2 * inner ℝ U V) 0 := by
    convert ((hasDerivAt_const (0 : ℝ) (‖U‖ ^ 2)).add
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (inner ℝ U V))).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖V‖ ^ 2)) using 1 <;> norm_num [q]
    rfl
  have hz := hloc.hasDerivAt_eq_zero hderiv
  linarith

theorem integral_inner_weakGrad_smoothGrad_eq_zero_of_minimizer
    (hΩ : IsOpen Ω) {u b : E → ℝ}
    (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    (hu0 : DeGiorgi.MemW01p 2 (fun x => u x - b x) Ω)
    (hmin : ∀ (v : E → ℝ), DeGiorgi.MemW01p 2 (fun x => v x - b x) Ω →
      ∀ hv : DeGiorgi.MemW1pWitness 2 v Ω,
        (∫ x in Ω, ‖hu.weakGrad x‖ ^ 2) ≤ ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2)
    {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  let hφw := DeGiorgi.smoothTestWitness hΩ hφ
  have hvariation (t : ℝ) : DeGiorgi.MemW01p 2
      (fun x => (u x + t * φ x) - b x) Ω := by
    have hv := hu0.add ((DeGiorgi.smoothTest_memH01 hΩ hφ).smul t)
    have heq : (fun x => (u x - b x) + t * φ x) =
        (fun x => (u x + t * φ x) - b x) := by funext x; ring
    exact heq ▸ hv
  have hnorm (t : ℝ) : ‖DeGiorgi.gradLpOfWitness hu‖ ^ 2 ≤
      ‖DeGiorgi.gradLpOfWitness hu + t • DeGiorgi.gradLpOfWitness hφw‖ ^ 2 := by
    rw [← gradLpOfWitness_add_smul, norm_gradLpOfWitness_sq_eq_integral,
      norm_gradLpOfWitness_sq_eq_integral]
    exact hmin _ (hvariation t) (hu.add (hφw.smul t))
  have hz := inner_eq_zero_of_norm_sq_min _ _ hnorm
  have heq : inner ℝ (DeGiorgi.gradLpOfWitness hu) (DeGiorgi.gradLpOfWitness hφw) =
      ∫ x in Ω, inner ℝ (hu.weakGrad x) (DeGiorgi.smoothGradField φ x) := by
    change (∫ x in Ω, inner ℝ (DeGiorgi.gradLpOfWitness hu x)
      (DeGiorgi.gradLpOfWitness hφw x)) = _
    apply integral_congr_ae
    filter_upwards [hu.weakGrad_memLp.coeFn_toLp, hφw.weakGrad_memLp.coeFn_toLp]
      with x hx hφx
    change inner ℝ (hu.weakGrad_memLp.toLp _ x) (hφw.weakGrad_memLp.toLp _ x) = _
    rw [hx, hφx]
    rfl
  exact heq.symm.trans hz

theorem integral_inner_weakGrad_smoothGrad_eq_zero_of_dirichlet_minimizer
    {ι : Type*} [Fintype ι] (hΩ : IsOpen Ω)
    {u b : E → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    (hu0 : ∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω)
    (hmin : ∀ (v : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
      ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
        (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
          ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2)
    (i : ι) {φ : E → ℝ} (hφ : DeGiorgi.IsSmoothTestOn Ω φ) :
    (∫ x in Ω, inner ℝ ((hu i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  classical
  apply integral_inner_weakGrad_smoothGrad_eq_zero_of_minimizer hΩ (hu i) (hu0 i) _ hφ
  intro v hv0 hv
  let w : E → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (Function.update (WithLp.ofLp (u x)) i (v x))
  have hw0 (j : ι) : DeGiorgi.MemW01p 2 (fun x => w x j - b x j) Ω := by
    by_cases hji : j = i
    · subst j
      simpa only [w, PiLp.toLp_apply, Function.update_self] using hv0
    · simpa only [w, PiLp.toLp_apply, Function.update_of_ne hji] using hu0 j
  let hw (j : ι) : DeGiorgi.MemW1pWitness 2 (fun x => w x j) Ω :=
    { memLp := by
        by_cases hji : j = i
        · subst j
          simpa only [w, PiLp.toLp_apply, Function.update_self] using hv.memLp
        · simpa only [w, PiLp.toLp_apply, Function.update_of_ne hji] using (hu j).memLp
      weakGrad := if j = i then hv.weakGrad else (hu j).weakGrad
      weakGrad_component_memLp := by
        intro k
        split
        · exact hv.weakGrad_component_memLp k
        · exact (hu j).weakGrad_component_memLp k
      isWeakGrad := by
        by_cases hji : j = i
        · subst j
          simpa only [ite_eq_left rfl, ite_true, w, PiLp.toLp_apply, Function.update_self]
            using hv.isWeakGrad
        · simpa only [ite_eq_right hji, w, PiLp.toLp_apply, Function.update_of_ne hji]
            using (hu j).isWeakGrad }
  have hm := hmin w hw0 hw
  have heq (j : ι) : (∫ x in Ω, ‖(hw j).weakGrad x‖ ^ 2) =
      if j = i then ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2
      else ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2 := by
    by_cases hji : j = i <;> simp only [hw, hji, ite_true, ite_false]
  simp_rw [heq] at hm
  have hsum : (∑ j, if j = i then ∫ x in Ω, ‖hv.weakGrad x‖ ^ 2
      else ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2) =
      (∫ x in Ω, ‖hv.weakGrad x‖ ^ 2) +
        ∑ j ∈ Finset.univ.erase i, ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · exact ite_eq_left rfl
    · apply Finset.sum_congr rfl
      intro j hj
      rw [ite_eq_right (Finset.mem_erase.mp hj).1]
  rw [hsum] at hm
  have hsumU := Finset.add_sum_erase Finset.univ
    (fun j => ∫ x in Ω, ‖(hu j).weakGrad x‖ ^ 2) (Finset.mem_univ i)
  rw [← hsumU] at hm
  exact (add_le_add_iff_right _).mp hm

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/EulerLagrange.lean ======

-- ====== begin DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/HarmonicMinimizer.lean ======
section


noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

local notation "E" => EuclideanSpace ℝ (Fin d)

theorem exists_weakly_harmonic_dirichlet_minimizer
    {ι : Type*} [Fintype ι] (hd : 2 ≤ d) (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {b : E → EuclideanSpace ℝ ι}
    (hb : ∀ i, DeGiorgi.MemW1p 2 (fun x => b x i) Ω) :
    ∃ (u : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => u x i - b x i) Ω) ∧
      ∃ hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω,
        (∀ (v : E → EuclideanSpace ℝ ι),
          (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
          ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
            (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
              ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2) ∧
        ∀ i (φ : E → ℝ), DeGiorgi.IsSmoothTestOn Ω φ →
          (∫ x in Ω, inner ℝ ((hu i).weakGrad x) (DeGiorgi.smoothGradField φ x)) = 0 := by
  let _ : NeZero d := ⟨by omega⟩
  have hb0 (i : ι) : DeGiorgi.MemW01p 2 (fun x => b x i - b x i) Ω := by
    simpa only [sub_self] using
      DeGiorgi.smoothTest_memH01 hΩ (DeGiorgi.IsSmoothTestOn.zero (Ω := Ω))
  obtain ⟨u, hu0, _, hu, hmin⟩ := exists_dirichlet_integral_minimizer hd hΩ hΩb hb
    (K := Set.univ) isClosed_univ ⟨b, hb0, Filter.Eventually.of_forall fun _ => mem_univ _⟩
  have hmin' : ∀ (v : E → EuclideanSpace ℝ ι),
      (∀ i, DeGiorgi.MemW01p 2 (fun x => v x i - b x i) Ω) →
      ∀ hv : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => v x i) Ω,
        (∑ i, ∫ x in Ω, ‖(hu i).weakGrad x‖ ^ 2) ≤
          ∑ i, ∫ x in Ω, ‖(hv i).weakGrad x‖ ^ 2 := by
    intro v hv0 hv
    exact hmin v hv0 (Filter.Eventually.of_forall fun _ => mem_univ _) hv
  exact ⟨u, hu0, hu, hmin', fun i φ hφ =>
    integral_inner_weakGrad_smoothGrad_eq_zero_of_dirichlet_minimizer hΩ hu hu0 hmin' i hφ⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean
end
end
-- ====== end DifferentialGeometry/Analysis/Sobolev/Euclidean/DirichletEnergy/HarmonicMinimizer.lean ======
