-- Adapted from LOT o011/x0019, PointConfigurations.lean at 7e56a20 (x0085).
-- Configuration charts from LOT o048/x0111, Configurations.lean, as shared
-- by o048/x0134 at 4587114 with the accepted DiskMeridians.Conf interface.
import Submission.Lib.DiskMeridians

/-! Unordered configurations in the plane and their local continuous listings. -/

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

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

private theorem hit_open {n : ℕ} {V : Set ℂ} (hV : IsOpen V) :
    IsOpen {K : Conf n | ((K.val : Set ℂ) ∩ V).Nonempty} :=
  (Compacts.isOpen_inter_nonempty_of_isOpen hV).preimage continuous_subtype_val

/-- In disjoint open neighborhoods of the points, nearby configurations have one point in
each neighborhood, and these points vary continuously. -/
theorem configuration_chart {n : ℕ} (K : Conf n) :
    ∃ (V : Set (Conf n)) (U : Fin n → Set ℂ), K ∈ V ∧ IsOpen V ∧
      (∀ i, IsOpen (U i)) ∧ Pairwise (Disjoint on U) ∧
      ∃ p : ∀ s : V, Fin n ≃ ((s.val.val : Compacts ℂ) : Set ℂ),
        (∀ s i, ((p s i).val) ∈ U i) ∧ ∀ i, Continuous (fun s => (p s i).val) := by
  classical
  let e := K.property.some
  have finK : (K.val : Set ℂ).Finite := Finite.of_equiv (Fin n) e
  obtain ⟨O,hO,hd⟩ := finK.t2_separation
  let U : Fin n → Set ℂ := fun i => O (e i)
  have disj : Pairwise (Disjoint on U) := fun i j h => hd (e i).2 (e j).2
    (fun eq => h (e.injective (Subtype.ext eq)))
  let V := {s : Conf n | ∀ i, ((s.val : Set ℂ) ∩ U i).Nonempty}
  have hV : IsOpen V := by
    simpa [V, Set.ofPred_forall] using isOpen_iInter_of_finite (fun i => hit_open (n := n) (hO (e i)).2)
  have hK : K ∈ V := fun i => ⟨e i, (e i).2, (hO (e i)).1⟩
  choose p hps hpu using fun (s : V) i => s.property i
  let b (s : V) (i : Fin n) : (s.val.val : Set ℂ) := ⟨p s i, hps s i⟩
  have inj (s : V) : Injective (b s) := by
    intro i j eq
    by_contra ne
    have h : p s i = p s j := congrArg Subtype.val eq
    exact (disj ne).le_bot ⟨hpu s i,h.symm ▸ hpu s j⟩
  have bij (s : V) : Bijective (b s) := by
    let a := s.val.property.some
    refine ⟨inj s, ?_⟩
    have hs := Finite.surjective_of_injective (a.symm.injective.comp (inj s))
    intro y
    obtain ⟨i,hi⟩ := hs (a.symm y)
    exact ⟨i, a.symm.injective hi⟩
  let l (s : V) := Equiv.ofBijective (b s) (bij s)
  refine ⟨V,U,hK,hV,fun i => (hO (e i)).2,disj,l, hpu, ?_⟩
  intro i
  rw [continuous_def]
  intro W hW
  have eq : (fun s : V => (l s i).val) ⁻¹' W =
      Subtype.val ⁻¹' {s : Conf n | ((s.val : Set ℂ) ∩ (U i ∩ W)).Nonempty} := by
    ext s
    constructor
    · intro hx
      exact ⟨_, (l s i).2, hpu s i, hx⟩
    · rintro ⟨y,hys,hyU,hyW⟩
      obtain ⟨j,hj⟩ := (l s).surjective ⟨y,hys⟩
      have hji : j = i := by
        by_contra ne
        have h : p s j = y := congrArg Subtype.val hj
        exact (disj ne).le_bot ⟨h ▸ hpu s j,hyU⟩
      subst j
      change (l s i).val ∈ W
      rwa [hj]
  rw [eq]
  exact (hit_open ((hO (e i)).2.inter hW)).preimage continuous_subtype_val

end Submission.Obl.Piccirillo__wordOfGeometricBraid
