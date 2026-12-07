-- Adapted from o048, session x0111, d16597b, ConfigurationPaths.lean.
import Mathlib
import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__halfTwistOfBranchMeridian

open Topology TopologicalSpace Set Function Filter
open Submission.Lib.DiskMeridians (Conf)

/-- The configuration represented by a listing of distinct points. -/
def confOf {n : ℕ} (p : Fin n → ℂ) (hi : Injective p) : Conf n :=
  ⟨⟨range p, (finite_range p).isCompact⟩, ⟨Equiv.ofInjective p hi⟩⟩

theorem conf_ext {n : ℕ} {K L : Conf n} (h : (K.val : Set ℂ) = L.val) : K = L :=
  Subtype.ext (SetLike.coe_injective h)

/-- Local continuous listings give a continuous map to the configuration space. -/
theorem continuousAt_conf {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → Conf n} {x : X}
    (p : X → Fin n → ℂ) (hc : ∀ i, ContinuousAt (fun t => p t i) x)
    (hp : ∀ᶠ t in 𝓝 x, ((f t).val : Set ℂ) = range (p t)) : ContinuousAt f x := by
  let := TopologicalSpace.vietoris ℂ
  have h : ContinuousAt (fun t => range (p t)) x :=
    vietoris.continuous_range_of_finite.continuousAt.comp (continuousAt_pi.mpr hc)
  apply (Topology.IsInducing.subtypeVal (t := {K : Compacts ℂ | Nonempty (Fin n ≃ (K : Set ℂ))})).continuousAt_iff.mpr
  apply Compacts.isEmbedding_coe.isInducing.continuousAt_iff.mpr
  exact h.congr (EventuallyEq.symm hp)

theorem continuous_confOf {X : Type*} [TopologicalSpace X] {n : ℕ}
    {p : X → Fin n → ℂ} (hi : ∀ x, Injective (p x)) (hc : ∀ i, Continuous (fun x => p x i)) :
    Continuous (fun x => confOf (p x) (hi x)) :=
  continuous_iff_continuousAt.mpr (fun _ => continuousAt_conf p (fun i => (hc i).continuousAt)
    (Eventually.of_forall fun _ => rfl))

/-- Complex affine interpolation connects any two listings without collisions.
Each pair of distinct labels excludes at most one complex interpolation parameter. -/
theorem joined_ordered_configurations {ι : Type*} [Finite ι] (p q : ι → ℂ)
    (hp : Injective p) (hq : Injective q) :
    Joined (⟨p,hp⟩ : {s : ι → ℂ // Injective s}) ⟨q,hq⟩ := by
  let f (z : ℂ) (i : ι) := p i + z * (q i - p i)
  let bad := {z : ℂ | ¬ Injective (f z)}
  have finite_bad : bad.Finite := by
    apply (finite_range (fun ij : ι × ι =>
      (p ij.2-p ij.1) / ((q ij.1-p ij.1)-(q ij.2-p ij.2)))).subset
    intro z hz
    obtain ⟨i,j,eq,ne⟩ := Function.not_injective_iff.mp hz
    change p i + z*(q i-p i) = p j + z*(q j-p j) at eq
    have h : q i-p i ≠ q j-p j := by
      intro hh
      rw [hh] at eq
      exact ne (hp (add_right_cancel eq))
    use (i,j)
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    linear_combination -eq
  have hi : (0 : ℂ) ∈ badᶜ := by simpa [bad,f] using hp
  have hj : (1 : ℂ) ∈ badᶜ := by simpa [bad,f] using hq
  have hpc := finite_bad.countable.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨γ,hγ⟩ := hpc.joinedIn 0 hi 1 hj
  have inj (t) : Injective (f (γ t)) := by simpa [bad] using hγ t
  refine ⟨⟨⟨fun t => ⟨f (γ t), inj t⟩, (continuous_pi fun i => ?_).subtype_mk _⟩,
    Subtype.ext ?_, Subtype.ext ?_⟩⟩
  · dsimp [f]; fun_prop
  · funext i; simp [f]
  · funext i; simp [f]

theorem joined_confOf {n : ℕ} (p q : Fin n → ℂ) (hp : Injective p) (hq : Injective q) :
    Joined (confOf p hp) (confOf q hq) := by
  let c (s : {f : Fin n → ℂ // Injective f}) := confOf s.val s.property
  have hc : Continuous c := continuous_confOf _ (fun i => (continuous_apply i).comp continuous_subtype_val)
  exact (joined_ordered_configurations p q hp hq).map hc

theorem joined_configurations {n : ℕ} (K L : Conf n) : Joined K L := by
  have rep (S : Conf n) : ∃ (p : Fin n → ℂ) (h : Injective p), S = confOf p h := by
    obtain ⟨e⟩ := S.property
    refine ⟨Subtype.val ∘ e, Subtype.val_injective.comp e.injective, conf_ext ?_⟩
    change _ = range (Subtype.val ∘ e)
    rw [e.surjective.range_comp, Subtype.range_coe]
  obtain ⟨p,hp,rfl⟩ := rep K
  obtain ⟨q,hq,rfl⟩ := rep L
  exact joined_confOf p q hp hq

end Submission.Obl.Piccirillo__halfTwistOfBranchMeridian
