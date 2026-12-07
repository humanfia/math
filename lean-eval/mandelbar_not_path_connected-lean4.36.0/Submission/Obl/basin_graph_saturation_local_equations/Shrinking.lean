import Submission.Port.RealIrreducible
import Submission.Obl.basin_graph_saturation_local_equations.Saturation

namespace Submission.Obl.basin_graph_saturation_local_equations

open Set Filter Topology Function Metric

/-- In an open subset of the plane a component is closed relative to that subset. -/
lemma closure_component_inter {P : Set ℂ} (hP : IsOpen P) (a : ℂ) :
    closure (connectedComponentIn P a) ∩ P ⊆ connectedComponentIn P a := by
  rintro w ⟨hw, hwP⟩
  have hwD : w ∈ connectedComponentIn P w := mem_connectedComponentIn hwP
  obtain ⟨v, hvw, hva⟩ := mem_closure_iff_nhds.mp hw _
    (hP.connectedComponentIn.mem_nhds hwD)
  have heq : connectedComponentIn P a = connectedComponentIn P w :=
    (connectedComponentIn_eq hva).trans (connectedComponentIn_eq hvw).symm
  exact heq.symm ▸ hwD

/-- Staying in the closure of a compactly contained inverse component in fact
means staying in the component itself. -/
lemma orbit_mem_component_of_mem_closure {F : ℂ → ℂ} {V : Set ℂ} {a w : ℂ}
    (hF : Continuous F) (hV : IsOpen V)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (hw : ∀ n : ℕ, F^[n] w ∈ closure (connectedComponentIn (F ⁻¹' V) a)) :
    ∀ n : ℕ, F^[n] w ∈ connectedComponentIn (F ⁻¹' V) a := by
  intro n
  apply closure_component_inter (hV.preimage hF) a
  refine ⟨hw n, ?_⟩
  change F (F^[n] w) ∈ V
  simpa only [iterate_succ_apply'] using hcompact (hw (n + 1))

/-- Compactness turns the infinite-orbit condition into a uniform finite
condition in every open neighbourhood of the trapped set. -/
theorem exists_uniform_stay_time {F : ℂ → ℂ} {K L W : Set ℂ}
    (hF : Continuous F) (hK : IsCompact K) (hW : IsOpen W) (hLW : L ⊆ W)
    (htrap : ∀ w : ℂ, (∀ n : ℕ, F^[n] w ∈ K) → w ∈ L) :
    ∃ N : ℕ, ∀ w : ℂ, (∀ j : ℕ, j ≤ N → F^[j] w ∈ K) → w ∈ W := by
  let T : ℕ → Set ℂ := fun n => {w | ∀ j : ℕ, j ≤ n → F^[j] w ∈ K}
  have hTc : ∀ n, IsClosed (T n) := by
    intro n
    simpa only [T, ofPred_forall, Set.preimage] using
      (isClosed_iInter fun j : ℕ => isClosed_iInter fun _ : j ≤ n =>
        hK.isClosed.preimage (hF.iterate j))
  have hTm : Antitone T := fun n m hnm w hw j hj => hw j (hj.trans hnm)
  have hdisj : Disjoint (K \ W) (⋂ n : ℕ, T n) := by
    rw [disjoint_left]
    intro w hw ht
    exact hw.2 (hLW (htrap w (fun j => mem_iInter.mp ht j j le_rfl)))
  obtain ⟨N, hN⟩ := (hK.diff hW).elim_directed_family_closed T hTc hdisj hTm.directed_ge
  refine ⟨N, fun w hw => ?_⟩
  by_contra hnot
  apply disjoint_left.mp hN _ hw
  exact ⟨by simpa using hw 0 (Nat.zero_le N), hnot⟩

/-- The filled-set hypothesis in the polynomial-like restriction lets us shrink
all sufficiently long inverse orbits into any neighbourhood of the basin closure. -/
theorem inverse_component_uniform_stay_time {F : ℂ → ℂ} {V L W : Set ℂ} {a : ℂ}
    (hF : Continuous F) (hV : IsOpen V) (hVb : Bornology.IsBounded V)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (hfilled : ∀ w : ℂ, (∀ n : ℕ, F^[n] w ∈ connectedComponentIn (F ⁻¹' V) a) → w ∈ L)
    (hW : IsOpen W) (hLW : L ⊆ W) :
    ∃ N : ℕ, ∀ w : ℂ,
      (∀ j : ℕ, j ≤ N → F^[j] w ∈ closure (connectedComponentIn (F ⁻¹' V) a)) →
      w ∈ W := by
  apply exists_uniform_stay_time hF
    (isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset hcompact)) hW hLW
  intro w hw
  exact hfilled w (orbit_mem_component_of_mem_closure hF hV hcompact hw)

/-- Every point has arbitrarily long inverse orbits in a surjective restriction. -/
lemma exists_inverse_orbit {F : ℂ → ℂ} {D V : Set ℂ}
    (hDV : D ⊆ V) (hs : SurjOn F D V) (n : ℕ) {v : ℂ} (hv : v ∈ V) :
    ∃ w : ℂ, (∀ j : ℕ, j < n → F^[j] w ∈ D) ∧ F^[n] w = v := by
  induction n generalizing v with
  | zero => exact ⟨v, by simp, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu, hFu⟩ := hs hv
    obtain ⟨w, hw, hFw⟩ := ih (hDV hu)
    refine ⟨w, fun j hj => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | rfl
      · exact hw j hjn
      · rwa [hFw]
    · rw [iterate_succ_apply', hFw, hFu]

/-- A conjugacy valid along a finite orbit can be iterated along that orbit. -/
lemma conjugacy_iterate_of_stays {F G E : ℂ → ℂ} {D : Set ℂ}
    (he : ∀ w ∈ D, E (F w) = G (E w)) {w : ℂ} {n : ℕ}
    (hw : ∀ j : ℕ, j < n → F^[j] w ∈ D) :
    E (F^[n] w) = G^[n] (E w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', he _ (hw n (Nat.lt_succ_self n)),
      ih (fun j hj => hw j (Nat.lt_succ_of_lt hj)), iterate_succ_apply']

/-- A compactly contained open inverse component maps onto its connected target
under a continuous open map. -/
theorem surjOn_inverse_component {F : ℂ → ℂ} {V : Set ℂ} {a : ℂ}
    (hF : Continuous F) (hFo : IsOpenMap F) (hV : IsOpen V) (hVc : IsConnected V)
    (ha : F a ∈ V) (hK : IsCompact (closure (connectedComponentIn (F ⁻¹' V) a))) :
    SurjOn F (connectedComponentIn (F ⁻¹' V) a) V := by
  let D := connectedComponentIn (F ⁻¹' V) a
  have hD : IsOpen D := (hV.preimage hF).connectedComponentIn
  have haD : a ∈ D := mem_connectedComponentIn ha
  have heq : (Subtype.val : V → ℂ) ⁻¹' (F '' D) =
      (Subtype.val : V → ℂ) ⁻¹' (F '' closure D) := by
    ext y
    constructor
    · rintro ⟨w, hw, he⟩
      exact ⟨w, subset_closure hw, he⟩
    · rintro ⟨w, hw, he⟩
      refine ⟨w, closure_component_inter (hV.preimage hF) a ⟨hw, ?_⟩, he⟩
      change F w ∈ V
      exact he.symm ▸ y.property
  have hclosed : IsClosed ((Subtype.val : V → ℂ) ⁻¹' (F '' D)) := by
    rw [heq]
    exact (hK.image hF).isClosed.preimage continuous_subtype_val
  have hopen : IsOpen ((Subtype.val : V → ℂ) ⁻¹' (F '' D)) :=
    (hFo D hD).preimage continuous_subtype_val
  let : ConnectedSpace V := isConnected_iff_connectedSpace.mp hVc
  have hall := (show IsClopen ((Subtype.val : V → ℂ) ⁻¹' (F '' D)) from
    ⟨hclosed, hopen⟩).eq_univ ⟨⟨F a, ha⟩, a, haD, rfl⟩
  intro v hv
  have hm : (⟨v, hv⟩ : V) ∈ (Subtype.val : V → ℂ) ⁻¹' (F '' D) := by rw [hall]; trivial
  exact hm

/-- The closed forward saturation is forward invariant whenever both maps are continuous. -/
lemma mapsTo_saturation {F G E : ℂ → ℂ} {V : Set ℂ}
    (hF : Continuous F) (hG : Continuous G) :
    MapsTo (Prod.map F G) (saturation F G E V) (saturation F G E V) := by
  apply MapsTo.closure _ (hF.prodMap hG)
  intro p hp
  obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp hp
  exact mem_iUnion.mpr ⟨n + 1, q, hq, iterate_succ_apply' _ _ _⟩

/-- Containment of the initial graph in a closed forward saturation implies
containment of its whole saturation. -/
lemma saturation_subset_of_graph_subset {F G E : ℂ → ℂ} {V W : Set ℂ}
    (hF : Continuous F) (hG : Continuous G)
    (hgraph : (fun w => (w, E w)) '' V ⊆ saturation F G E W) :
    saturation F G E V ⊆ saturation F G E W := by
  apply closure_minimal _ (isClosed_saturation F G E W)
  intro p hp
  obtain ⟨n, q, hq, rfl⟩ := mem_iUnion.mp hp
  exact (mapsTo_saturation hF hG).iterate n (hgraph hq)

/-- Shrinking the initial graph to any open neighbourhood of the trapped set
leaves its closed forward saturation unchanged. -/
theorem saturation_eq_of_shrink {F G E : ℂ → ℂ} {V L W : Set ℂ} {a : ℂ}
    (hF : Continuous F) (hG : Continuous G) (hFo : IsOpenMap F)
    (hV : IsOpen V) (hVc : IsConnected V) (hVb : Bornology.IsBounded V)
    (ha : F a ∈ V)
    (hcompact : closure (connectedComponentIn (F ⁻¹' V) a) ⊆ V)
    (hfilled : ∀ w : ℂ, (∀ n : ℕ, F^[n] w ∈ connectedComponentIn (F ⁻¹' V) a) → w ∈ L)
    (he : ∀ w ∈ connectedComponentIn (F ⁻¹' V) a, E (F w) = G (E w))
    (hW : IsOpen W) (hLW : L ⊆ W) (hWV : W ⊆ V) :
    saturation F G E W = saturation F G E V := by
  apply Subset.antisymm
  · apply saturation_subset_of_graph_subset hF hG
    rintro _ ⟨w, hw, rfl⟩
    exact graph_mem_saturation F G E (hWV hw)
  · obtain ⟨N, hN⟩ := inverse_component_uniform_stay_time hF hV hVb hcompact hfilled hW hLW
    have hs := surjOn_inverse_component hF hFo hV hVc ha
      (isCompact_of_isClosed_isBounded isClosed_closure (hVb.subset hcompact))
    apply saturation_subset_of_graph_subset hF hG
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, hFw⟩ := exists_inverse_orbit (subset_closure.trans hcompact) hs (N + 1) hv
    have hwW : w ∈ W := hN w (fun j hj => subset_closure (hw j (Nat.lt_succ_of_le hj)))
    have hp := iterate_pair_mem_saturation F G E hwW (N + 1)
    rwa [← conjugacy_iterate_of_stays he hw, hFw] at hp

end Submission.Obl.basin_graph_saturation_local_equations
