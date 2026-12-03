import Submission.Lib.RankedDilation

namespace Submission.Obl.E197__realizes_countable_phase_tower

open Submission.Lib.RankedDilation
open Filter Set Function
open scoped Topology

/-- The links here use absolute stage indices. -/
structure Tower (e : Bool → ℕ → ℕ) where
  stage : ℕ → Model
  realizes : ∀ n, (stage n).Realizes e
  dyadic : ∀ n j, ∃ k : ℕ, (stage n).scale j = (2 : ℝ) ^ k
  link : ℕ → ℕ → ℕ → ℕ
  comp : ∀ {l m n}, l ≤ m → m ≤ n → link l n = link m n ∘ link l m
  factor : ∀ {m n}, m ≤ n → IsFactor (stage n) (stage m) (link m n)

abbrev block (n : ℕ) := Nat.pair (n+1)
abbrev ordinary := Nat.pair 0

theorem continuous_coords (i : ℕ → ℕ) : Continuous (project i) :=
  continuous_pi fun j ↦ continuous_apply (i j)

namespace Tower

variable {e : Bool → ℕ → ℕ} (T : Tower e)

/-- Block zero records the ordinary coordinates directly from each sampled stage. -/
def pad (n i : ℕ) : ℕ :=
  match i.unpair.1 with
  | 0 => (T.stage n).ordinaryCoordinate i.unpair.2
  | m+1 => T.link m n i.unpair.2

theorem pad_block (m n : ℕ) : T.pad n ∘ block m = T.link m n := by
  funext j
  simp [comp_apply, pad, block]

theorem pad_ordinary (n d : ℕ) :
    T.pad n (ordinary d) = (T.stage n).ordinaryCoordinate d := by
  simp [pad, ordinary]

theorem project_pad_block (m n : ℕ) (z : Phase) :
    project (block m) (project (T.pad n) z) = project (T.link m n) z := by
  change project (T.pad n ∘ block m) z = _
  rw [T.pad_block]

/-- Compatibility of the first blocks as witnessed in block n. -/
def groupAt (n : ℕ) : AddSubgroup Phase where
  carrier := {x | project (block n) x ∈ (T.stage n).group ∧
    project ordinary x = project (T.stage n).ordinaryCoordinate (project (block n) x) ∧
    ∀ m ≤ n, project (block m) x = project (T.link m n) (project (block n) x)}
  zero_mem' := ⟨(T.stage n).group.zero_mem, rfl, fun _ _ ↦ rfl⟩
  add_mem' := by
    rintro x y ⟨hx, ho, hl⟩ ⟨hy, hp, hm⟩
    exact ⟨(T.stage n).group.add_mem hx hy, congrArg₂ (· + ·) ho hp,
      fun m h ↦ congrArg₂ (· + ·) (hl m h) (hm m h)⟩
  neg_mem' := by
    rintro x ⟨hx, ho, hl⟩
    exact ⟨(T.stage n).group.neg_mem hx, congrArg Neg.neg ho, fun m h ↦ congrArg Neg.neg (hl m h)⟩

theorem closed_groupAt (n : ℕ) : IsClosed (T.groupAt n : Set Phase) := by
  have h := (T.realizes n).2.2.1.preimage (continuous_coords (block n))
  change IsClosed (project (block n) ⁻¹' (T.stage n).group ∩
    ({x | project ordinary x = project (T.stage n).ordinaryCoordinate (project (block n) x)} ∩
     {x | ∀ m ≤ n, project (block m) x = project (T.link m n) (project (block n) x)}))
  apply h.inter
  apply (isClosed_eq (continuous_coords ordinary)
    ((continuous_coords _).comp (continuous_coords (block n)))).inter
  change IsClosed {x : Phase | ∀ m, ∀ _ : m ≤ n,
    project (block m) x = project (T.link m n) (project (block n) x)}
  simp only [ofPred_forall]
  exact isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦ isClosed_eq
    (continuous_coords _) ((continuous_coords _).comp (continuous_coords _))

def group : AddSubgroup Phase := ⨅ n, T.groupAt n

theorem closed_group : IsClosed (T.group : Set Phase) := by
  rw [group, AddSubgroup.coe_iInf]
  exact isClosed_iInter T.closed_groupAt

theorem pad_mem_groupAt {n t : ℕ} (h : n ≤ t) {z : Phase} (hz : z ∈ (T.stage t).group) :
    project (T.pad t) z ∈ T.groupAt n := by
  obtain ⟨himage, -, hord⟩ := T.factor h
  change project (block n) _ ∈ _ ∧ project ordinary _ = _ ∧ ∀ m ≤ n, project (block m) _ = _
  simp only [project_pad_block]
  refine ⟨himage.subset (mem_image_of_mem _ hz), ?_, fun m hm ↦ ?_⟩
  · funext d
    change z (T.pad t (ordinary d)) = _
    rw [pad_ordinary]
    exact hord z hz d
  · rw [T.comp hm h]
    rfl

theorem project_group (n : ℕ) : project (block n) '' (T.group : Set Phase) = (T.stage n).group := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (show x ∈ T.groupAt n from AddSubgroup.mem_iInf.mp hx n).1
  intro z hz
  have hlift (j : ℕ) : ∃ y ∈ (T.stage (n+j)).group, project (T.link n (n+j)) y = z := by
    rw [← (T.factor (Nat.le_add_right n j)).1] at hz
    exact hz
  choose y hy hproj using hlift
  let x (j : ℕ) := project (T.pad (n+j)) (y j)
  obtain ⟨u, -, s, hs, hlim⟩ := isCompact_univ.tendsto_subseq (fun j ↦ mem_univ (x j))
  refine ⟨u, AddSubgroup.mem_iInf.mpr (fun m ↦ ?_), ?_⟩
  · apply (T.closed_groupAt m).mem_of_tendsto hlim
    filter_upwards [hs.tendsto_atTop.eventually_ge_atTop m] with j hj
    exact T.pad_mem_groupAt (by omega) (hy (s j))
  · apply tendsto_nhds_unique (((continuous_coords (block n)).tendsto u).comp hlim)
    convert (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ z) atTop (𝓝 z)) using 1
    funext j
    exact (T.project_pad_block n _ _).trans (hproj _)

theorem coord_eventually_agrees (i : ℕ) :
    ∀ᶠ n in atTop, ∀ x ∈ T.group, project (T.pad n) (project (block n) x) i = x i := by
  obtain ⟨l, d, rfl⟩ : ∃ l d, i = Nat.pair l d := ⟨_, _, (Nat.pair_unpair i).symm⟩
  cases l with
  | zero =>
    filter_upwards with n x hx
    have h : x ∈ T.groupAt n := AddSubgroup.mem_iInf.mp hx n
    change project (block n) x (T.pad n (ordinary d)) = _
    rw [pad_ordinary]
    exact congrFun h.2.1.symm d
  | succ m =>
    filter_upwards [eventually_ge_atTop m] with n hmn x hx
    have h : x ∈ T.groupAt n := AddSubgroup.mem_iInf.mp hx n
    exact congrFun ((T.project_pad_block m n _).trans (h.2.2 m hmn).symm) d

theorem tendsto_pad_of_mem {x : Phase} (hx : x ∈ T.group) :
    Tendsto (fun n ↦ project (T.pad n) (project (block n) x)) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_const_nhds.congr' ((T.coord_eventually_agrees i).mono fun n h ↦ (h x hx).symm)

theorem char_agrees (γ : ℕ →₀ ℤ) :
    ∀ᶠ n in atTop, ∀ x ∈ T.group,
      characterValue γ (project (T.pad n) (project (block n) x)) = characterValue γ x := by
  filter_upwards [(eventually_all_finset γ.support).mpr
    (fun i _ ↦ T.coord_eventually_agrees i)] with n h x hx
  exact Finset.sum_congr rfl fun i hi ↦ congrArg (γ i • ·) (h i hi x hx)

theorem vanishes_iff (γ : ℕ →₀ ℤ) :
    ∀ᶠ n in atTop,
      (∀ x ∈ T.group, characterValue γ x = 0) ↔
      ∀ z ∈ (T.stage n).group, characterValue γ (project (T.pad n) z) = 0 := by
  filter_upwards [T.char_agrees γ] with n h
  constructor
  · intro hzero z hz
    obtain ⟨x, hx, rfl⟩ := (T.project_group n).superset hz
    exact (h x hx).trans (hzero x hx)
  · intro hzero x hx
    rw [← h x hx]
    exact hzero _ ((T.project_group n).subset (mem_image_of_mem _ hx))

def shift (i : ℕ) : AddCircle (1 : ℝ) :=
  match i.unpair.1 with
  | 0 => (T.stage 0).shift ((T.stage 0).ordinaryCoordinate i.unpair.2)
  | m+1 => (T.stage m).shift i.unpair.2

theorem shift_block (n : ℕ) : project (block n) T.shift = (T.stage n).shift := by
  funext d
  simp [project, shift, block]

theorem tendsto_pad_shift :
    Tendsto (fun n ↦ project (T.pad n) (T.stage n).shift) atTop (𝓝 T.shift) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨l, d, rfl⟩ : ∃ l d, i = Nat.pair l d := ⟨_, _, (Nat.pair_unpair i).symm⟩
  apply tendsto_const_nhds.congr'
  cases l with
  | zero =>
    filter_upwards with n
    obtain ⟨-, hs, ho⟩ := T.factor (Nat.zero_le n)
    have hz := (T.realizes n).2.2.2.1
    simp only [shift, Nat.unpair_pair, project, pad]
    exact ((ho _ hz d).trans (congrFun hs _)).symm
  | succ m =>
    filter_upwards [eventually_ge_atTop m] with n hmn
    simp only [shift, Nat.unpair_pair, project, pad]
    exact (congrFun (T.factor hmn).2.1 d).symm

theorem shift_mem : T.shift ∈ T.group := by
  apply AddSubgroup.mem_iInf.mpr
  intro m
  apply (T.closed_groupAt m).mem_of_tendsto T.tendsto_pad_shift
  filter_upwards [eventually_ge_atTop m] with n h
  exact T.pad_mem_groupAt h (T.realizes n).2.2.2.1

end Tower
end Submission.Obl.E197__realizes_countable_phase_tower
