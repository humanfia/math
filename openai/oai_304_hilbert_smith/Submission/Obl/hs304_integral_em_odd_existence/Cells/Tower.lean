import Mathlib
import Submission.Obl.hs304_integral_em_odd_existence.Cells.Stage
import Submission.Obl.hs304_integral_em_odd_existence.Cells.SeqColim
import LeanPool.WhiteheadTheorem.HomotopyGroup.InducedMaps

/-!
# Killing the homotopy groups above `n`

Starting from a pointed space `(X₀, x₀)`, stage `i + 1` attaches `(n + i + 2)`-balls to stage `i`
along all `(n + i + 1)`-dimensional generalized loops at the base point. The sequential colimit
`Y` has the homotopy groups of `X₀` in degrees `≤ n` and trivial homotopy groups above `n`
(at the base point).
-/

namespace Submission.Obl.hs304_integral_em_odd_existence

open scoped unitInterval Topology
open Submission.Lib.HS304LocalInterfaces
open Submission.Obl.hs304_sphere_telescope_lower_connectivity

noncomputable section

theorem homotopicRel_of_eq {P Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {f f' g g' : C(P, Y)} {S : Set P} (h : f.HomotopicRel g S) (hf : ∀ p, f p = f' p)
    (hg : ∀ p, g p = g' p) : f'.HomotopicRel g' S := by
  have e1 : f = f' := ContinuousMap.ext hf
  have e2 : g = g' := ContinuousMap.ext hg
  subst e1 e2
  exact h

/-- Attaching maps for one killing step: all `k`-dimensional generalized loops at `x`. -/
def killMaps (k : ℕ) (hk : 0 < k) (X : TopCat.{0}) (x : X) :
    GenLoop (Fin k) X x → C(Sphere k, X) :=
  fun γ => genLoopSphereMap hk γ

/-- The killing tower: each stage with its base point. -/
def killTower (n : ℕ) (X₀ : TopCat.{0}) (x₀ : X₀) : ℕ → Σ X : TopCat.{0}, X
  | 0 => ⟨X₀, x₀⟩
  | i + 1 =>
    ⟨TopCat.of (Attach (killMaps (n + 1 + i) (by omega) (killTower n X₀ x₀ i).1
        (killTower n X₀ x₀ i).2)),
      Attach.ι _ (killTower n X₀ x₀ i).2⟩

namespace KillTower

variable (n : ℕ) (X₀ : TopCat.{0}) (x₀ : X₀)

/-- The `i`-th stage. -/
abbrev St (i : ℕ) : TopCat.{0} := (killTower n X₀ x₀ i).1

/-- The base point of the `i`-th stage. -/
abbrev pt (i : ℕ) : St n X₀ x₀ i := (killTower n X₀ x₀ i).2

theorem st_succ (i : ℕ) : St n X₀ x₀ (i + 1) =
    TopCat.of (Attach (killMaps (n + 1 + i) (by omega) (St n X₀ x₀ i) (pt n X₀ x₀ i))) := rfl

/-- The attaching maps of stage `i + 1`. -/
abbrev φs (i : ℕ) := killMaps (n + 1 + i) (by omega) (St n X₀ x₀ i) (pt n X₀ x₀ i)

/-- The inclusion of a stage into the next one. -/
def incl (i : ℕ) : C(St n X₀ x₀ i, St n X₀ x₀ (i + 1)) :=
  Attach.ι (φs n X₀ x₀ i)

theorem pt_succ (i : ℕ) : pt n X₀ x₀ (i + 1) = Attach.ι (φs n X₀ x₀ i) (pt n X₀ x₀ i) := rfl

theorem isClosedEmbedding_incl (i : ℕ) : Topology.IsClosedEmbedding (incl n X₀ x₀ i) :=
  Attach.isClosedEmbedding_ι _

theorem injective_incl (i : ℕ) : Function.Injective (incl n X₀ x₀ i) :=
  Attach.ι_injective _

theorem t1Space [T1Space X₀] : ∀ i, T1Space (St n X₀ x₀ i)
  | 0 => inferInstanceAs (T1Space X₀)
  | i + 1 => by
    have := t1Space i
    exact Attach.t1Space _

theorem pathConnectedSpace [PathConnectedSpace X₀] : ∀ i, PathConnectedSpace (St n X₀ x₀ i)
  | 0 => inferInstanceAs (PathConnectedSpace X₀)
  | i + 1 => by
    have := pathConnectedSpace i
    exact Attach.pathConnectedSpace _

/-- The colimit of the tower. -/
abbrev Lim : Type := SeqColim (fun i => St n X₀ x₀ i) (incl n X₀ x₀)

/-- The inclusion of a stage into the colimit. -/
abbrev J (i : ℕ) : C(St n X₀ x₀ i, Lim n X₀ x₀) :=
  SeqColim.ι (fun i => St n X₀ x₀ i) (incl n X₀ x₀) i

theorem J_succ (i : ℕ) (x : St n X₀ x₀ i) :
    J n X₀ x₀ (i + 1) (Attach.ι (φs n X₀ x₀ i) x) = J n X₀ x₀ i x :=
  SeqColim.ι_succ (fun i => St n X₀ x₀ i) (incl n X₀ x₀) i x

theorem J_succ_comp {P : Type*} [TopologicalSpace P] (i : ℕ) (g : C(P, St n X₀ x₀ i)) :
    (J n X₀ x₀ (i + 1)).comp ((Attach.ι (φs n X₀ x₀ i)).comp g) = (J n X₀ x₀ i).comp g := by
  ext p; exact J_succ n X₀ x₀ i (g p)

theorem J_injective (i : ℕ) : Function.Injective (J n X₀ x₀ i) :=
  SeqColim.ι_injective _ _ (injective_incl n X₀ x₀) i

theorem J_pt : ∀ i, J n X₀ x₀ i (pt n X₀ x₀ i) = J n X₀ x₀ 0 x₀
  | 0 => rfl
  | i + 1 => by rw [pt_succ, J_succ, J_pt i]

/-- The base point of the colimit. -/
abbrev y₀ : Lim n X₀ x₀ := J n X₀ x₀ 0 x₀

/-! ### Killing above `n` -/

theorem kill_claim : ∀ (i d : ℕ), n < d → d ≤ n + i →
    ∀ γ : C(Fin d → I, St n X₀ x₀ i), (∀ s ∈ Cube.boundary (Fin d), γ s = pt n X₀ x₀ i) →
      ((J n X₀ x₀ i).comp γ).HomotopicRel (ContinuousMap.const _ (y₀ n X₀ x₀))
        (Cube.boundary (Fin d))
  | 0, d, hnd, hdi, _, _ => absurd hdi (by omega)
  | i + 1, d, hnd, hdi, γ, hγ => by
    -- stage `i + 1` attaches balls along `(n + 1 + i)`-dimensional loops
    have hdk : d ≤ n + 1 + i := by omega
    obtain ⟨γ₀, hγ₀, hh⟩ := Attach.exists_cube_lift
      (φs n X₀ x₀ i) hdk (pt n X₀ x₀ i) γ hγ
    have h1 : ((J n X₀ x₀ (i + 1)).comp γ).HomotopicRel ((J n X₀ x₀ i).comp γ₀)
        (Cube.boundary (Fin d)) :=
      homotopicRel_of_eq (hh.symm.comp_continuousMap (J n X₀ x₀ (i + 1))) (fun _ => rfl)
        (fun s => J_succ n X₀ x₀ i (γ₀ s))
    by_cases hdn : d ≤ n + i
    · exact h1.trans (kill_claim i d hnd hdn γ₀ hγ₀)
    · obtain rfl : d = n + 1 + i := by omega
      have hk := Attach.cube_kill
        (φs n X₀ x₀ i) (by omega)
        (pt n X₀ x₀ i) γ₀ ⟨γ₀, hγ₀⟩
        (fun s => by
          have := genLoopSphereMap_comp (by omega) (⟨γ₀, hγ₀⟩ : GenLoop _ _ _)
          exact ContinuousMap.congr_fun this s) hγ₀
      have h2 := homotopicRel_of_eq (hk.comp_continuousMap (J n X₀ x₀ (i + 1)))
        (f' := (J n X₀ x₀ i).comp γ₀) (g' := ContinuousMap.const _ (y₀ n X₀ x₀))
        (fun s => J_succ n X₀ x₀ i (γ₀ s))
        (fun s => (J_succ n X₀ x₀ i (pt n X₀ x₀ i)).trans (J_pt n X₀ x₀ i))
      exact h1.trans h2

/-! ### Degrees at most `n` -/

theorem surj_claim {d : ℕ} (hd : d ≤ n) : ∀ (i : ℕ) (γ : C(Fin d → I, St n X₀ x₀ i)),
    (∀ s ∈ Cube.boundary (Fin d), γ s = pt n X₀ x₀ i) →
    ∃ γ₀ : C(Fin d → I, X₀), (∀ s ∈ Cube.boundary (Fin d), γ₀ s = x₀) ∧
      ((J n X₀ x₀ 0).comp γ₀).HomotopicRel ((J n X₀ x₀ i).comp γ) (Cube.boundary (Fin d))
  | 0, γ, hγ => ⟨γ, hγ, ContinuousMap.HomotopicRel.refl _⟩
  | i + 1, γ, hγ => by
    obtain ⟨γ₁, hγ₁, hh⟩ := Attach.exists_cube_lift
      (φs n X₀ x₀ i) (by omega)
      (pt n X₀ x₀ i) γ hγ
    obtain ⟨γ₀, hγ₀, h0⟩ := surj_claim hd i γ₁ hγ₁
    refine ⟨γ₀, hγ₀, h0.trans ?_⟩
    exact homotopicRel_of_eq (hh.comp_continuousMap (J n X₀ x₀ (i + 1)))
      (fun s => J_succ n X₀ x₀ i (γ₁ s)) (fun _ => rfl)

theorem inj_claim {d : ℕ} (hd : d ≤ n) (γ₁ γ₂ : C(Fin d → I, X₀)) : ∀ (i : ℕ)
    (H : C(I × (Fin d → I), St n X₀ x₀ i)),
    (∀ s, J n X₀ x₀ i (H (0, s)) = J n X₀ x₀ 0 (γ₁ s)) →
    (∀ s, J n X₀ x₀ i (H (1, s)) = J n X₀ x₀ 0 (γ₂ s)) →
    (∀ t, ∀ s ∈ Cube.boundary (Fin d), J n X₀ x₀ i (H (t, s)) = J n X₀ x₀ 0 (γ₁ s)) →
    γ₁.HomotopicRel γ₂ (Cube.boundary (Fin d))
  | 0, H, h0, h1, hb => by
    have i0 := J_injective n X₀ x₀ 0
    exact ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := fun s => i0 (h0 s)
      map_one_left := fun s => i0 (h1 s)
      prop' := fun t s hs => i0 (hb t s hs) }⟩
  | i + 1, H, h0, h1, hb => by
    let Z : Set (I × (Fin d → I)) :=
      {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 ∈ Cube.boundary (Fin d)}
    have hrange : ∀ y : X₀, ∀ q : St n X₀ x₀ (i + 1), J n X₀ x₀ (i + 1) q = J n X₀ x₀ 0 y →
        q ∈ Set.range (Attach.ι (φs n X₀ x₀ i)) := by
      intro y q hq
      obtain ⟨z, hz⟩ := SeqColim.range_ι_mono (fun i => St n X₀ x₀ i) (incl n X₀ x₀)
        (Nat.zero_le i) ⟨y, rfl⟩
      refine ⟨z, J_injective n X₀ x₀ (i + 1) ?_⟩
      rw [J_succ]
      exact hz.trans hq.symm
    have hZ : ∀ z ∈ Z, H z ∈ Set.range (Attach.ι (φs n X₀ x₀ i)) := by
      rintro ⟨t, s⟩ (h | h | h)
      · simp only at h; subst h; exact hrange _ _ (h0 s)
      · simp only at h; subst h; exact hrange _ _ (h1 s)
      · exact hrange _ _ (hb t s h)
    obtain ⟨H', hH', -⟩ := Attach.exists_lift_rel (φs n X₀ x₀ i)
      (Attach.dimH_interval_cube_lt (by omega)) H Z hZ
    have hJ : ∀ z ∈ Z, J n X₀ x₀ i (H' z) = J n X₀ x₀ (i + 1) (H z) := by
      intro z hz
      exact (J_succ n X₀ x₀ i (H' z)).symm.trans (congrArg (J n X₀ x₀ (i + 1)) (hH' z hz))
    exact inj_claim hd γ₁ γ₂ i H'
      (fun s => (hJ (0, s) (Or.inl rfl)).trans (h0 s))
      (fun s => (hJ (1, s) (Or.inr (Or.inl rfl))).trans (h1 s))
      (fun t s hs => (hJ (t, s) (Or.inr (Or.inr hs))).trans (hb t s hs))

/-! ### The colimit -/

variable [T1Space X₀]

theorem hcl : ∀ i, Topology.IsClosedEmbedding (incl n X₀ x₀ i) := isClosedEmbedding_incl n X₀ x₀

theorem pi_subsingleton_above {d : ℕ} (hd : n < d) :
    Subsingleton (HomotopyGroup.Pi d (Lim n X₀ x₀) (y₀ n X₀ x₀)) := by
  have hT : ∀ i, T1Space (St n X₀ x₀ i) := t1Space n X₀ x₀
  have key : ∀ γ : GenLoop (Fin d) (Lim n X₀ x₀) (y₀ n X₀ x₀),
      (⟦γ⟧ : HomotopyGroup.Pi d (Lim n X₀ x₀) (y₀ n X₀ x₀)) = ⟦GenLoop.const⟧ := by
    intro γ
    obtain ⟨i, hi, γ', hγ'⟩ := SeqColim.exists_lift_of_compact_ge (fun i => St n X₀ x₀ i)
      (incl n X₀ x₀) (hcl n X₀ x₀) γ.1 d
    have hb : ∀ s ∈ Cube.boundary (Fin d), γ' s = pt n X₀ x₀ i := by
      intro s hs
      apply J_injective n X₀ x₀ i
      have := ContinuousMap.congr_fun hγ' s
      simp only [ContinuousMap.comp_apply] at this
      exact this.trans ((γ.2 s hs).trans (J_pt n X₀ x₀ i).symm)
    have h := kill_claim n X₀ x₀ i d hd (by omega) γ' hb
    rw [hγ'] at h
    exact Quotient.sound h
  exact ⟨fun a b => by
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i a b
    exact (key a).trans (key b).symm⟩

theorem inducedMap_bijective {d : ℕ} (hd : d ≤ n) :
    Function.Bijective (HomotopyGroup.inducedMap d x₀ (J n X₀ x₀ 0)) := by
  have hT : ∀ i, T1Space (St n X₀ x₀ i) := t1Space n X₀ x₀
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn
    induction b using Quotient.inductionOn
    rename_i γ₁ γ₂
    have hh : GenLoop.Homotopic (GenLoop.inducedMap d x₀ (J n X₀ x₀ 0) γ₁)
        (GenLoop.inducedMap d x₀ (J n X₀ x₀ 0) γ₂) := Quotient.exact hab
    obtain ⟨H⟩ := hh
    obtain ⟨i, H', hH'⟩ := SeqColim.exists_lift_of_compact (fun i => St n X₀ x₀ i)
      (incl n X₀ x₀) (hcl n X₀ x₀) H.toContinuousMap
    have hval : ∀ p, J n X₀ x₀ i (H' p) = H p := fun p => ContinuousMap.congr_fun hH' p
    apply Quotient.sound
    exact inj_claim n X₀ x₀ hd γ₁.1 γ₂.1 i H'
      (fun s => (hval (0, s)).trans (H.apply_zero s))
      (fun s => (hval (1, s)).trans (H.apply_one s))
      (fun t s hs => (hval (t, s)).trans (H.eq_fst t hs))
  · intro b
    induction b using Quotient.inductionOn
    rename_i γ
    obtain ⟨i, γ', hγ'⟩ := SeqColim.exists_lift_of_compact (fun i => St n X₀ x₀ i)
      (incl n X₀ x₀) (hcl n X₀ x₀) γ.1
    have hb : ∀ s ∈ Cube.boundary (Fin d), γ' s = pt n X₀ x₀ i := by
      intro s hs
      apply J_injective n X₀ x₀ i
      have := ContinuousMap.congr_fun hγ' s
      simp only [ContinuousMap.comp_apply] at this
      exact this.trans ((γ.2 s hs).trans (J_pt n X₀ x₀ i).symm)
    obtain ⟨γ₀, hγ₀, hh⟩ := surj_claim n X₀ x₀ hd i γ' hb
    refine ⟨⟦⟨γ₀, hγ₀⟩⟧, Quotient.sound ?_⟩
    rw [hγ'] at hh
    exact hh

theorem lim_pathConnectedSpace [PathConnectedSpace X₀] : PathConnectedSpace (Lim n X₀ x₀) := by
  have hP : ∀ i, PathConnectedSpace (St n X₀ x₀ i) := pathConnectedSpace n X₀ x₀
  have hall : ∀ y : Lim n X₀ x₀, Joined (y₀ n X₀ x₀) y := by
    intro y
    obtain ⟨i, x, rfl⟩ := SeqColim.exists_ι (fun i => St n X₀ x₀ i) (incl n X₀ x₀) y
    have h := (PathConnectedSpace.joined (pt n X₀ x₀ i) x).map (J n X₀ x₀ i).continuous
    rw [J_pt] at h
    exact h
  exact ⟨⟨y₀ n X₀ x₀⟩, fun a b => (hall a).symm.trans (hall b)⟩

end KillTower

/-- **Killing homotopy groups above `n`.** -/
theorem exists_kill_above (n : ℕ) (X₀ : TopCat.{0}) [T1Space X₀] [PathConnectedSpace X₀]
    (x₀ : X₀) :
    ∃ (Y : TopCat.{0}) (j : C(X₀, Y)), PathConnectedSpace Y ∧
      (∀ d ≤ n, Function.Bijective (HomotopyGroup.inducedMap d x₀ j)) ∧
      (∀ d, n < d → Subsingleton (HomotopyGroup.Pi d Y (j x₀))) :=
  ⟨TopCat.of (KillTower.Lim n X₀ x₀), KillTower.J n X₀ x₀ 0,
    KillTower.lim_pathConnectedSpace n X₀ x₀,
    fun _ hd => KillTower.inducedMap_bijective n X₀ x₀ hd,
    fun _ hd => KillTower.pi_subsingleton_above n X₀ x₀ hd⟩

end

end Submission.Obl.hs304_integral_em_odd_existence
