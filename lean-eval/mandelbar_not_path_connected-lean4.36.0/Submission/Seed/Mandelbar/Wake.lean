import Submission.Port.RealIrreducible
import ChallengeDeps

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Wakes without cords: the topological half of the first split

`NoCordFrom M B c₀`: no path inside `M` sits at `c₀` at a time `t₀ < 1` and stays outside
`closure B` afterwards ("the umbilical cord of `B` does not land at `c₀`").

* `not_joinedIn_of_noCord` (**child C3**): if `B` is open, `x ∈ B`, `y ∉ closure B` and no
  cord starts at any point of `frontier B ∩ M`, then `x` and `y` cannot be joined in `M`
  (look at the last time the path is in `closure B`).
* `not_joinedIn_of_noExit`: the same with an arbitrary closed set `F` in place of `closure B`
  (weaker hypothesis; `NoCordFrom M B = NoExitFrom M (closure B)`).
* `noExitFrom_of_local`: a local criterion. `NoExitFrom M F c₀` holds as soon as, for some
  `r > 0`, no path-connected subset of `(M \ F) ∩ ball c₀ r` has `c₀` in its closure. This is
  the form in which the Hubbard–Schleicher comb ("the parameter rays accumulate on a whole
  sub-arc") is used.
* `noCordFrom_iff`, `not_joinedIn_of_noCord_unfolded`: `NoCordFrom` written out, the way the
  split's frozen types state it (a frozen type cannot name a seed definition); definitional.
-/

open Set unitInterval Topology

namespace Submission.Seed.Mandelbar

/-- No path in `M` leaves `c₀` at a time `t₀ < 1` and stays outside the closed set `F`
afterwards. -/
def NoExitFrom (M F : Set ℂ) (c₀ : ℂ) : Prop :=
  ∀ (γ : C(I, ℂ)) (t₀ : I), (∀ t, γ t ∈ M) → γ t₀ = c₀ → t₀ < 1 →
    (∀ t, t₀ < t → γ t ∉ F) → False

/-- "No cord": no path in `M` sits at `c₀` at time `t₀ < 1` and stays outside `closure B`
after. -/
def NoCordFrom (M B : Set ℂ) (c₀ : ℂ) : Prop :=
  ∀ (γ : C(I, ℂ)) (t₀ : I), (∀ t, γ t ∈ M) → γ t₀ = c₀ → t₀ < 1 →
    (∀ t, t₀ < t → γ t ∉ closure B) → False

theorem noCordFrom_iff_noExitFrom (M B : Set ℂ) (c₀ : ℂ) :
    NoCordFrom M B c₀ ↔ NoExitFrom M (closure B) c₀ := Iff.rfl

/-- `NoCordFrom` unfolded, as the frozen statements of the split write it (a frozen type
cannot name a seed definition). Definitional: `Iff.rfl`, and `exact` moves between the two
forms. -/
theorem noCordFrom_iff (M B : Set ℂ) (c₀ : ℂ) :
    NoCordFrom M B c₀ ↔ ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval), (∀ t, γ t ∈ M) →
      γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → False := Iff.rfl

/-- **Child C3** (first-split topology lemma, last exit from `closure B`). -/
theorem not_joinedIn_of_noCord {M B : Set ℂ} (hB : IsOpen B) {x y : ℂ}
    (hx : x ∈ B) (hy : y ∉ closure B)
    (h : ∀ c₀ ∈ frontier B ∩ M, NoCordFrom M B c₀) : ¬ JoinedIn M x y := by
  rintro ⟨p, hp⟩
  set S : Set I := {t | p t ∈ closure B}
  have hSc : IsClosed S := isClosed_closure.preimage p.continuous
  have hS0 : (0 : I) ∈ S := by simp [S, subset_closure hx]
  set t₀ := sSup S
  have ht₀S : t₀ ∈ S := hSc.sSup_mem ⟨0, hS0⟩
  have ht₀1 : t₀ < 1 := by
    refine lt_of_le_of_ne le_one' ?_
    intro h1
    have : p t₀ ∈ closure B := ht₀S
    rw [h1, Path.target] at this
    exact hy this
  have hnot : ∀ t, t₀ < t → p t ∉ closure B := fun t ht hmem =>
    absurd (le_sSup (show t ∈ S from hmem)) (not_le.2 ht)
  have hfr : p t₀ ∈ frontier B := by
    refine ⟨ht₀S, ?_⟩
    rw [hB.interior_eq]
    intro hin
    have hev : ∀ᶠ t in nhds t₀, p t ∈ B := p.continuous.continuousAt.preimage_mem_nhds
      (hB.mem_nhds hin)
    have hev' : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀), p t ∈ B := nhdsWithin_le_nhds hev
    have hne : (nhdsWithin t₀ (Ioi t₀)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht₀1⟩
    obtain ⟨t, ht, htB⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact hnot t htB (subset_closure ht)
  exact h _ ⟨hfr, hp t₀⟩ p.toContinuousMap t₀ hp rfl ht₀1 hnot

/-- **Child C3, as the split states it**: `not_joinedIn_of_noCord` with `NoCordFrom` unfolded
(`noCordFrom_iff`), since a frozen type cannot name `NoCordFrom`. The child's closer. -/
theorem not_joinedIn_of_noCord_unfolded : ∀ {M B : Set ℂ}, IsOpen B → ∀ {x y : ℂ}, x ∈ B →
    y ∉ closure B → (∀ c₀ ∈ frontier B ∩ M, ∀ (γ : C(unitInterval, ℂ)) (t₀ : unitInterval),
      (∀ t, γ t ∈ M) → γ t₀ = c₀ → t₀ < 1 → (∀ t, t₀ < t → γ t ∉ closure B) → False) →
    ¬ JoinedIn M x y :=
  @not_joinedIn_of_noCord

/-- Closed-set version of C3: last exit from a closed set `F`. Only the points of
`frontier F ∩ M` need to be cord-free. -/
theorem not_joinedIn_of_noExit {M F : Set ℂ} (hF : IsClosed F) {x y : ℂ}
    (hx : x ∈ F) (hy : y ∉ F)
    (h : ∀ c₀ ∈ frontier F ∩ M, NoExitFrom M F c₀) : ¬ JoinedIn M x y := by
  rintro ⟨p, hp⟩
  set S : Set I := {t | p t ∈ F}
  have hSc : IsClosed S := hF.preimage p.continuous
  have hS0 : (0 : I) ∈ S := by simp [S, hx]
  set t₀ := sSup S
  have ht₀S : t₀ ∈ S := hSc.sSup_mem ⟨0, hS0⟩
  have ht₀1 : t₀ < 1 := by
    refine lt_of_le_of_ne le_one' ?_
    intro h1
    have : p t₀ ∈ F := ht₀S
    rw [h1, Path.target] at this
    exact hy this
  have hnot : ∀ t, t₀ < t → p t ∉ F := fun t ht hmem =>
    absurd (le_sSup (show t ∈ S from hmem)) (not_le.2 ht)
  have hfr : p t₀ ∈ frontier F := by
    refine ⟨subset_closure ht₀S, ?_⟩
    intro hin
    have hev : ∀ᶠ t in nhds t₀, p t ∈ interior F :=
      p.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hin)
    have hev' : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀), p t ∈ interior F := nhdsWithin_le_nhds hev
    have hne : (nhdsWithin t₀ (Ioi t₀)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, ht₀1⟩
    obtain ⟨t, ht, htB⟩ := (hev'.and self_mem_nhdsWithin).exists
    exact hnot t htB (interior_subset ht)
  exact h _ ⟨hfr, hp t₀⟩ p.toContinuousMap t₀ hp rfl ht₀1 hnot

/-- C3 for an open `B`, derived from the closed version. -/
theorem not_joinedIn_of_noCord' {M B : Set ℂ} {x y : ℂ}
    (hx : x ∈ closure B) (hy : y ∉ closure B)
    (h : ∀ c₀ ∈ frontier (closure B) ∩ M, NoCordFrom M B c₀) : ¬ JoinedIn M x y :=
  not_joinedIn_of_noExit isClosed_closure hx hy h

/-- Local criterion for `NoExitFrom`: if near `c₀` no path-connected piece of `M \ F`
accumulates at `c₀`, then no path in `M` can leave `c₀` and avoid `F` afterwards. -/
theorem noExitFrom_of_local {M F : Set ℂ} {c₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ S : Set ℂ, IsPathConnected S → S ⊆ (M \ F) ∩ Metric.ball c₀ r →
      c₀ ∉ closure S) : NoExitFrom M F c₀ := by
  intro γ t₀ hγM hγ0 ht₀ hγF
  -- a right-neighbourhood `[t₀, u)` of `t₀` is mapped into `ball c₀ r`
  have hev : {t : I | γ t ∈ Metric.ball c₀ r} ∈ 𝓝 t₀ := by
    have := γ.continuous.continuousAt (x := t₀)
    rw [ContinuousAt, hγ0] at this
    exact this (Metric.ball_mem_nhds c₀ hr)
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds hev ⟨1, ht₀⟩
  -- work on the real line: `g = γ ∘ projIcc 0 1`
  let g : ℝ → ℂ := fun x => γ (projIcc (0 : ℝ) 1 zero_le_one x)
  have hg : Continuous g := γ.continuous.comp continuous_projIcc
  have hab : (t₀ : ℝ) < (u : ℝ) := hu
  set S : Set ℂ := g '' Ioo (t₀ : ℝ) (u : ℝ)
  have hSconn : IsPathConnected S :=
    ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr hab)).image hg
  have hSsub : S ⊆ (M \ F) ∩ Metric.ball c₀ r := by
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    have hxI : x ∈ Icc (0 : ℝ) 1 :=
      ⟨t₀.2.1.trans hx1.le, hx2.le.trans u.2.2⟩
    have hproj : projIcc (0 : ℝ) 1 zero_le_one x = ⟨x, hxI⟩ := projIcc_of_mem _ hxI
    have hlt : t₀ < (⟨x, hxI⟩ : I) := hx1
    have hlt' : (⟨x, hxI⟩ : I) < u := hx2
    simp only [g, hproj]
    exact ⟨⟨hγM _, hγF _ hlt⟩, hsub ⟨hlt.le, hlt'⟩⟩
  apply h S hSconn hSsub
  have hg0 : g (t₀ : ℝ) = c₀ := by
    simp only [g, projIcc_of_mem _ t₀.2]
    exact hγ0
  have hlim : Filter.Tendsto g (nhdsWithin (t₀ : ℝ) (Ioo (t₀ : ℝ) (u : ℝ))) (𝓝 c₀) := by
    rw [← hg0]
    exact hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hne : (nhdsWithin (t₀ : ℝ) (Ioo (t₀ : ℝ) (u : ℝ))).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hab.ne]
    exact ⟨le_rfl, hab.le⟩
  exact mem_closure_of_tendsto hlim
    (eventually_mem_nhdsWithin.mono fun x hx => (⟨x, hx, rfl⟩ : g x ∈ S))

end Submission.Seed.Mandelbar
