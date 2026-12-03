import Submission.Obl.hs304_exponential_trotter_space.Basic

noncomputable section

namespace Submission.Obl.hs304_exponential_trotter_space

open Filter Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

theorem TrotterLaw.scale_add (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (s : ℝ) (v w : Curves G) : scale s (A v w) = A (scale s v) (scale s w) := by
  symm
  apply TrotterLaw.unique A hA (scale s v) (scale s w) (scale s (A v w))
  intro t
  have heq : approximant (scale s v) (scale s w) t = approximant v w (s * t) := by
    funext n
    simp only [approximant, scale_apply, mul_div_assoc]
  rw [heq]
  exact hA v w (s * t)

theorem TrotterLaw.add_scale (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (r s : ℝ) (v : Curves G) : A (scale r v) (scale s v) = scale (r + s) v := by
  apply TrotterLaw.unique A hA (scale r v) (scale s v) (scale (r + s) v)
  intro t
  have heq : approximant (scale r v) (scale s v) t =
      fun _ => v (Multiplicative.ofAdd ((r + s) * t)) := by
    funext n
    simp only [approximant, scale_apply, ← map_mul, ← ofAdd_add]
    have ht : r * (t / ((n + 1 : ℕ) : ℝ)) + s * (t / ((n + 1 : ℕ) : ℝ)) =
        ((r + s) * t) / ((n + 1 : ℕ) : ℝ) := by ring
    rw [ht]
    exact curve_power v ((r + s) * t) n
  rw [heq]
  exact tendsto_const_nhds

@[instance_reducible]
def additiveGroup (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (hassoc : ∀ u v w, A (A u v) w = A u (A v w))
    (hcomm : ∀ v w, A v w = A w v) : AddCommGroup (Curves G) := by
  letI : Add (Curves G) := ⟨A⟩
  letI : Zero (Curves G) := ⟨1⟩
  letI : Neg (Curves G) := ⟨scale (-1)⟩
  letI : AddGroup (Curves G) := AddGroup.ofLeftAxioms hassoc
    (TrotterLaw.one_left A hA) (TrotterLaw.neg_left A hA)
  exact { add_comm := hcomm }

@[instance_reducible]
def realModule (A : Curves G → Curves G → Curves G) (hA : TrotterLaw A)
    (hassoc : ∀ u v w, A (A u v) w = A u (A v w))
    (hcomm : ∀ v w, A v w = A w v) :
    letI := additiveGroup A hA hassoc hcomm
    Module ℝ (Curves G) := by
  letI := additiveGroup A hA hassoc hcomm
  exact {
    smul := scale
    one_smul := by
      intro v
      apply ContinuousMonoidHom.ext
      intro t
      change v (Multiplicative.ofAdd (1 * Multiplicative.toAdd t)) = v t
      simp
    mul_smul := by
      intro r s v
      apply ContinuousMonoidHom.ext
      intro t
      change v (Multiplicative.ofAdd ((r * s) * Multiplicative.toAdd t)) =
        v (Multiplicative.ofAdd (s * (r * Multiplicative.toAdd t)))
      rw [mul_assoc, mul_left_comm r s]
    smul_zero := by
      intro s
      apply ContinuousMonoidHom.ext
      intro t
      rfl
    smul_add := TrotterLaw.scale_add A hA
    add_smul := fun r s v => (TrotterLaw.add_scale A hA r s v).symm
    zero_smul := by
      intro v
      apply ContinuousMonoidHom.ext
      intro t
      change v (Multiplicative.ofAdd (0 * Multiplicative.toAdd t)) = 1
      simp }

theorem topological_additiveGroup (A : Curves G → Curves G → Curves G)
    (hA : TrotterLaw A) (hassoc : ∀ u v w, A (A u v) w = A u (A v w))
    (hcomm : ∀ v w, A v w = A w v)
    (hc : Continuous (fun p : Curves G × Curves G => A p.1 p.2)) :
    letI := additiveGroup A hA hassoc hcomm
    IsTopologicalAddGroup (Curves G) := by
  letI := additiveGroup A hA hassoc hcomm
  exact {
    continuous_add := hc
    continuous_neg := continuous_scale.comp (continuous_const.prodMk continuous_id) }

theorem continuous_realModule (A : Curves G → Curves G → Curves G)
    (hA : TrotterLaw A) (hassoc : ∀ u v w, A (A u v) w = A u (A v w))
    (hcomm : ∀ v w, A v w = A w v) :
    letI := additiveGroup A hA hassoc hcomm
    letI := realModule A hA hassoc hcomm
    ContinuousSMul ℝ (Curves G) := by
  letI := additiveGroup A hA hassoc hcomm
  letI := realModule A hA hassoc hcomm
  exact ⟨continuous_scale⟩

end Submission.Obl.hs304_exponential_trotter_space
