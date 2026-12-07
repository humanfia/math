import Submission.Lib.DiskMeridians

/-! Unordered configurations in the plane and the covering that marks one of their points. -/

namespace Submission.Obl.Piccirillo__bandWordOfBraidedBoundary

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

abbrev MarkedConf (n : ℕ) := {x : Conf n × ℂ // x.2 ∈ x.1.val}

def forgetMark {n : ℕ} (x : MarkedConf n) : Conf n := x.val.1

theorem continuous_forgetMark {n : ℕ} : Continuous (@forgetMark n) :=
  continuous_fst.comp continuous_subtype_val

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

theorem covering_forgetMark {n : ℕ} : IsCoveringMap (@forgetMark n) := by
  intro K
  apply IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Fin n)
  obtain ⟨V,U,hK,hV,ho,disj,p,hp,c⟩ := configuration_chart K
  refine ⟨inferInstance, V, hK, hV, hV.preimage continuous_forgetMark, ?_⟩
  let B := forgetMark ⁻¹' V
  let center (x : B) : V := ⟨x.val.val.1,x.property⟩
  let label (x : B) := (p (center x)).symm ⟨x.val.val.2,x.val.property⟩
  have lab_mem (x : B) : x.val.val.2 ∈ U (label x) := by
    simpa [label] using hp (center x) (label x)
  have hl : Continuous label := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply continuousAt_const.congr
    have hz : Continuous (fun y : B => y.val.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    filter_upwards [hz.continuousAt ((ho (label x)).mem_nhds (lab_mem x))] with y hy
    by_contra ne
    exact (disj ne).le_bot ⟨hy,lab_mem y⟩
  let homeo : B ≃ₜ V × Fin n :=
    { toFun := fun x => (center x,label x)
      invFun := fun si => ⟨⟨(si.1.val,(p si.1 si.2).val), (p si.1 si.2).property⟩,si.1.property⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; refine Prod.ext ?_ ?_
        · rfl
        exact congrArg Subtype.val ((p (center x)).apply_symm_apply _)
      right_inv := fun ⟨s,i⟩ => Prod.ext rfl ((p s).symm_apply_apply i)
      continuous_toFun := (continuous_forgetMark.comp continuous_subtype_val |>.subtype_mk _).prodMk hl
      continuous_invFun := by
        apply Continuous.subtype_mk; apply Continuous.subtype_mk
        exact (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_prod_of_discrete_right.mpr c) }
  exact ⟨homeo,fun _ => rfl⟩

end Submission.Obl.Piccirillo__bandWordOfBraidedBoundary
