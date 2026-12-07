-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/Diameters.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Subdivision

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric LeanEval.KnotTheory Filter
open scoped Topology

/-- The open ball with the indicated interval of a unit-speed line as diameter. -/
noncomputable def diameterBall (γ : ℝ → R3) (l r : ℝ) : Set R3 :=
  ball (γ ((l+r)/2)) ((r-l)/2)

theorem diameterBall_subset {γ : ℝ → R3} (speed : Isometry γ)
    {l l' r' r : ℝ} (h₁ : l ≤ l') (h₂ : r' ≤ r) :
    diameterBall γ l' r' ⊆ diameterBall γ l r := by
  apply ball_subset_ball'
  rw [speed.dist_eq, Real.dist_eq]
  rcases le_total ((l'+r')/2) ((l+r)/2) with ha | ha
  · rw [abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr ha)]
    linarith

theorem point_mem_diameterBall {γ : ℝ → R3} (speed : Isometry γ) (l r t : ℝ) :
    γ t ∈ diameterBall γ l r ↔ t ∈ Ioo l r := by
  change dist (γ t) (γ ((l+r)/2)) < (r-l)/2 ↔ _
  rw [speed.dist_eq, Real.dist_eq, abs_lt]
  change _ ∧ _ ↔ l < t ∧ t < r
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem diameterBall_disjoint {γ : ℝ → R3} (speed : Isometry γ) {l c r : ℝ}
    (h : l ≤ r) : Disjoint (diameterBall γ l c) (diameterBall γ c r) := by
  apply ball_disjoint_ball
  rw [speed.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith)]
  linarith

/-- The qualitative relative problem on a single diameter. Its modification
can be arbitrarily large inside the ball. -/
def StraightensDiameters : Prop :=
  ∀ (γ : ℝ →ᵃ[ℝ] R3), Isometry γ → ∀ l r : ℝ, l < r → ∀ h : R3 ≃ₜ R3,
    PLAt h (γ l) → PLAt h (γ r) →
    ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧
      ∀ t ∈ Icc l r, PLAt (u.trans h) (γ t)

theorem PLAt.congr {f g : R3 → R3} {x : R3} (hf : PLAt f x) (he : g =ᶠ[𝓝 x] f) :
    PLAt g x := by
  obtain ⟨F, hF⟩ := hf
  refine ⟨F, ?_⟩
  filter_upwards [hF, he] with y hy hy' using hy' ▸ hy

/-- Disjoint source corrections have the displacement bound of a single
correction. In particular, bisection need not add the errors of the two children. -/
theorem disjoint_displacement {u v : R3 ≃ₜ R3} {U V : Set R3} (hu : SupportedIn u U)
    (hv : SupportedIn v V) (disj : Disjoint U V) {D : ℝ}
    (du : ∀ x, dist (u x) x < D) (dv : ∀ x, dist (v x) x < D) :
    ∀ x, dist ((u.trans v) x) x < D := by
  intro x
  change dist (v (u x)) x < D
  by_cases hx : x ∈ U
  · rw [hv.eq_off (Set.disjoint_left.mp disj (hu.mapsTo hx))]
    exact du x
  · rw [hu.eq_off hx]
    exact dv x

/-- A diameter property admitting a qualitative replacement and arbitrarily
small midpoint preparation yields uniform control by dyadic subdivision. -/
theorem subdivide_prepared (γ : ℝ →ᵃ[ℝ] R3) (speed : Isometry γ)
    (Q : ℝ → ℝ → (R3 ≃ₜ R3) → Prop)
    (replace : ∀ l r, l<r → ∀ h, Q l r h → ∃ u : R3 ≃ₜ R3,
      SupportedIn u (diameterBall γ l r) ∧ ∀ t ∈ Icc l r, PLAt (u.trans h) (γ t))
    (prepare : ∀ l r, l<r → ∀ h, Q l r h → ∀ ρ : ℝ, 0<ρ → ρ ≤ (r-l)/2 →
      ∃ v : R3 ≃ₜ R3, SupportedIn v (ball (γ ((l+r)/2)) ρ) ∧
        Q l ((l+r)/2) (v.trans h) ∧ Q ((l+r)/2) r (v.trans h)) (n : ℕ) :
    ∀ l r : ℝ, l < r → ∀ h : R3 ≃ₜ R3, Q l r h →
    ∀ η > 0, ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧
      (∀ t ∈ Icc l r, PLAt (u.trans h) (γ t)) ∧
      ∀ x, dist (u x) x < (r-l) * (1/2)^n + η := by
  induction n with
  | zero =>
    intro l r hlr h prop η hη
    obtain ⟨u, hu, hpl⟩ := replace l r hlr h prop
    refine ⟨u, hu, hpl, fun x => ?_⟩
    have hd := hu.dist_lt (half_pos (sub_pos.mpr hlr)) x
    simp only [pow_zero, mul_one]
    linarith
  | succ n ih =>
    intro l r hlr h prop η hη
    let c := (l+r)/2
    have hlc : l < c := by dsimp [c]; linarith
    have hcr : c < r := by dsimp [c]; linarith
    let ρ := min ((r-l)/2) (η/4)
    have hρ : 0 < ρ := lt_min (half_pos (sub_pos.mpr hlr)) (by positivity)
    obtain ⟨v,hv,sl,sr⟩ := prepare l r hlr h prop ρ hρ (min_le_left ..)
    have hv' : SupportedIn v (diameterBall γ l r) := hv.mono (ball_subset_ball (min_le_left ..))
    obtain ⟨u₁, s₁, p₁, d₁⟩ := ih l c hlc (v.trans h) sl (η/2) (half_pos hη)
    obtain ⟨u₂, s₂, p₂, d₂⟩ := ih c r hcr (v.trans h) sr (η/2) (half_pos hη)
    let u := u₁.trans u₂
    have disj := diameterBall_disjoint (c := c) speed hlr.le
    have su : SupportedIn u (diameterBall γ l r) :=
      (s₁.mono (diameterBall_subset speed le_rfl hcr.le)).trans
        (s₂.mono (diameterBall_subset speed hlc.le le_rfl))
    have hdhalf : r-c = c-l := by dsimp [c]; ring
    have du := disjoint_displacement s₁ s₂ disj d₁ (fun x => hdhalf ▸ d₂ x)
    refine ⟨u.trans v, su.trans hv', ?_, fun x => ?_⟩
    · intro t ht
      by_cases htc : t ≤ c
      · apply (p₁ t ⟨ht.1, htc⟩).congr
        have out : u₁ (γ t) ∉ diameterBall γ c r := by
          by_cases hL : γ t ∈ diameterBall γ l c
          · exact Set.disjoint_left.mp disj (s₁.mapsTo hL)
          · rw [s₁.eq_off hL]
            exact mt (point_mem_diameterBall speed ..).mp (fun hh => (not_lt.mpr htc) hh.1)
        exact (((s₂.eq_near out).comp_tendsto u₁.continuous.continuousAt).fun_comp (v.trans h))
      · apply (p₂ t ⟨(lt_of_not_ge htc).le, ht.2⟩).congr
        have out : γ t ∉ diameterBall γ l c :=
          mt (point_mem_diameterBall speed ..).mp (fun hh => htc hh.2.le)
        exact (s₁.eq_near out).fun_comp (u₂.trans (v.trans h))
    · have dv := hv.dist_lt hρ (u x)
      have hmove : dist ((u.trans v) x) x ≤ dist (v (u x)) (u x) + dist (u x) x :=
        dist_triangle _ _ _
      have hmesh : (r-l) * (1/2:ℝ)^(n+1) = (c-l) * (1/2:ℝ)^n := by
        dsimp [c]; rw [pow_succ]; ring
      rw [hmesh]
      linarith [du x, show ρ ≤ η/4 from min_le_right ..]

/-- Subdivide the diameter and budget separately for the corrections at
the new midpoints. All bounds are in the source metric of the original chart. -/
theorem subdivide_diameter (straight : StraightensDiameters)
    (γ : ℝ →ᵃ[ℝ] R3) (speed : Isometry γ) (n : ℕ) :
    ∀ l r : ℝ, l < r → ∀ h : R3 ≃ₜ R3, PLAt h (γ l) → PLAt h (γ r) →
    ∀ η > 0, ∃ u : R3 ≃ₜ R3, SupportedIn u (diameterBall γ l r) ∧
      (∀ t ∈ Icc l r, PLAt (u.trans h) (γ t)) ∧
      ∀ x, dist (u x) x < (r-l) * (1/2)^n + η := by
  intro l r lt h hl hr η hη
  apply subdivide_prepared γ speed (fun l r h => PLAt h (γ l) ∧ PLAt h (γ r))
    (fun l r lt h hp => straight γ speed l r lt h hp.1 hp.2) _ n l r lt h ⟨hl,hr⟩ η hη
  intro l r lt h hb ρ hρ bound
  obtain ⟨v,hv,_,mid⟩ := install_germ h hb.1 (γ ((l+r)/2)) hρ
  have sup : SupportedIn v (diameterBall γ l r) := hv.mono (ball_subset_ball bound)
  have out {t : ℝ} (ht : t ∉ Ioo l r) (hg : PLAt h (γ t)) : PLAt (v.trans h) (γ t) :=
    hg.congr ((sup.eq_near (mt (point_mem_diameterBall speed ..).mp ht)).fun_comp h)
  exact ⟨v,hv,⟨out (fun hh => lt_irrefl _ hh.1) hb.1,mid⟩,mid,out (fun hh => lt_irrefl _ hh.2) hb.2⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
