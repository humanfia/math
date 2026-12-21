/- Adapted from same-tree o118, session x0403, commit e7c10fed5411f37bc0c8883909b31c49461b039e,
   Submission/Obl/k4_extremal_profile_setup/Coarsening.lean (namespace renamed; any
   earlier provenance is kept below). -/
import Submission.Obl.k4_finite_width_path_realization.Toolkit.Horizon
import Submission.Obl.k4_finite_width_path_realization.Toolkit.AngularCoarsening

/-!
# Coarsening an exact problem to an earlier endpoint

Paper, Section 2.4 and Lemma 4.1 (proof): coarsening a cap-class problem to an endpoint
`0 < r ≤ L` keeps the trajectory and incidence data and the profile on `[0, r]`; only the
joint angular densities at the new terminal depth `r` are new.  They exist because the
coarse joint observation is an exact function of the fine one (the dyadic bins nest), and
their typical angular ceiling is the angular coarsening estimate (Lemma 2.9).  The new
terminal cap is a hypothesis.

Main result: `Data.Valid.coarsen`.
-/

namespace Submission.Obl.k4_finite_width_path_realization

open MeasureTheory Filter Set
open scoped ENNReal

/-- The reference measure of joint terminal-angular observations. -/
noncomputable abbrev jointRef : Measure JointObservation :=
  (volume.prod Measure.count).prod Measure.count

/-- The joint terminal-angular observation at hidden width `a` and angular width `b`. -/
noncomputable def jointObs (B a b : ℝ) (p : Incidence) : JointObservation :=
  (obs B a p, fun j : Fin 2 => ⌊(v p.1) j / b⌋)

/-- The angular label at width `b`. -/
noncomputable def angLabel (b : ℝ) (p : Incidence) : Fin 2 → ℤ :=
  fun j : Fin 2 => ⌊(v p.1) j / b⌋

/-- The selected incidence measure of one world. -/
noncomputable def Data.sel (p : Data) (k : ℕ) (γ : Fin (p.W k)) : Measure Incidence :=
  ((p.ν k γ).prod volume).restrict (p.E k γ)

/-- The coarse joint densities: Radon-Nikodym derivatives of the coarse joint laws. -/
noncomputable def Data.coarseJoint (p : Data) (r : ℝ) (k : ℕ) (γ : Fin (p.W k)) (u : ℝ) :
    JointObservation → ℝ≥0∞ :=
  ((p.sel k γ).map (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u))).rnDeriv jointRef

/-- The coarsening of a problem to the endpoint `r`, with terminal cap `D`. -/
noncomputable def Data.coarsen (p : Data) (r D : ℝ) : Data :=
  { p with L := r, d := D, G := p.coarseJoint r }

theorem measurable_obs (B a : ℝ) : Measurable (obs B a) := by
  unfold obs x
  fun_prop

theorem measurable_angLabel (b : ℝ) : Measurable (angLabel b) := by
  unfold angLabel v
  fun_prop

theorem measurable_jointObs (B a b : ℝ) : Measurable (jointObs B a b) := by
  unfold jointObs obs x v
  fun_prop

/-! ### The dyadic factorization of coarse observations -/

/-- Integer maps are quasi-measure-preserving for counting measure. -/
theorem qmp_count_int (g : ℤ → ℤ) :
    Measure.QuasiMeasurePreserving g (Measure.count : Measure ℤ) Measure.count := by
  refine ⟨(measurable_of_countable g).aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (measurable_of_countable g) hs]
  rw [Measure.count_eq_zero_iff] at h0 ⊢
  simp [h0]

/-- The hidden-bin coarsening of a joint observation. -/
noncomputable def coarsenJoint (N r s : ℝ) (z : JointObservation) : JointObservation :=
  (Submission.Lib.K4Homogenization.coarsenObservation N r s z.1, z.2)

theorem measurable_coarsenJoint (N r s : ℝ) : Measurable (coarsenJoint N r s) :=
  ((Submission.Lib.K4Homogenization.measurable_coarsenObservation N r s).comp
    measurable_fst).prodMk measurable_snd

theorem qmp_coarsenJoint (N r s : ℝ) :
    Measure.QuasiMeasurePreserving (coarsenJoint N r s) jointRef jointRef := by
  have h1 : Measure.QuasiMeasurePreserving
      (Prod.map (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
        (fun j : ℤ => j /
          (Submission.Lib.K4Homogenization.observationRefinement N r s : ℤ)))
      (volume.prod Measure.count) (volume.prod Measure.count) :=
    MeasureTheory.QuasiMeasurePreserving.prodMap (Measure.QuasiMeasurePreserving.id _)
      (qmp_count_int _)
  exact MeasureTheory.QuasiMeasurePreserving.prodMap h1
    (Measure.QuasiMeasurePreserving.id (Measure.count : Measure (Fin 2 → ℤ)))

theorem obs_coarsen {N r s : ℝ} (B : ℝ) (hN : 1 ≤ N) (hrs : r ≤ s) (p : Incidence) :
    obs B (δ N r) p =
      Submission.Lib.K4Homogenization.coarsenObservation N r s (obs B (δ N s) p) :=
  Submission.Lib.K4Homogenization.observation_factorization
    (fun p : Incidence => (WithLp.toLp 2 ![p.2, (x p.1 p.2) 1, (x p.1 p.2) 2] :
      EuclideanSpace ℝ (Fin 3)))
    (fun p : Incidence => B * (x p.1 p.2) 3) hN hrs p

theorem jointObs_coarsen {N r s : ℝ} (B b : ℝ) (hN : 1 ≤ N) (hrs : r ≤ s) (p : Incidence) :
    jointObs B (δ N r) b p = coarsenJoint N r s (jointObs B (δ N s) b p) := by
  simp only [jointObs, coarsenJoint, obs_coarsen B hN hrs]

/-! ### Basic facts about valid problems -/

section Valid

variable {p : Data}

theorem Data.Valid.sel_le_one (hp : p.Valid) (k : ℕ) (γ : Fin (p.W k)) :
    p.sel k γ univ ≤ 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨M, D, htemp⟩, _⟩ := hp
  obtain ⟨_, _, _, hγ, _⟩ := htemp k
  obtain ⟨hprob, _, _, _, _, _, _, _, hsub, _⟩ := hγ γ
  have := hprob
  rw [Data.sel, Measure.restrict_apply_univ]
  calc ((p.ν k γ).prod volume) (p.E k γ)
      ≤ ((p.ν k γ).prod volume) (univ ×ˢ Icc (0 : ℝ) 1) := measure_mono hsub
    _ = 1 := by simp

theorem Data.Valid.sel_finite (hp : p.Valid) (k : ℕ) (γ : Fin (p.W k)) :
    IsFiniteMeasure (p.sel k γ) :=
  ⟨(hp.sel_le_one k γ).trans_lt ENNReal.one_lt_top⟩

theorem Data.Valid.pure_law (hp : p.Valid) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ p.L)
    (k : ℕ) (γ : Fin (p.W k)) :
    Measurable (p.g k γ r) ∧
      (p.sel k γ).map (obs (p.B k γ) (δ (p.N k) r)) =
        (volume.prod Measure.count).withDensity (p.g k γ r) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hg, _⟩ := hp
  exact hg k γ r hr hrL

theorem Data.Valid.joint_law (hp : p.Valid) (k : ℕ) (γ : Fin (p.W k)) {u : ℝ}
    (hu : 0 < u) (huL : u ≤ p.η * p.L) :
    Measurable (p.G k γ u) ∧
      (p.sel k γ).map (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u)) =
        jointRef.withDensity (p.G k γ u) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hG, _⟩ := hp
  exact hG k γ u hu huL

/-- The coarse joint law at an earlier depth has the coarse joint density. -/
theorem Data.Valid.coarse_joint_law (hp : p.Valid) {r : ℝ} (hrL : r ≤ p.L)
    (k : ℕ) (γ : Fin (p.W k)) {u : ℝ} (hu : 0 < u) (huL : u ≤ p.η * p.L) :
    (p.sel k γ).map (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u)) =
      jointRef.withDensity (p.coarseJoint r k γ u) := by
  have := hp.sel_finite k γ
  have hN : 1 ≤ p.N k := le_trans (by norm_num) (hp.N_ge k)
  have hfac : jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) =
      coarsenJoint (p.N k) r p.L ∘ jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) := by
    funext q
    exact jointObs_coarsen _ _ hN hrL q
  have hac : (p.sel k γ).map (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u)) ≪ jointRef := by
    rw [hfac, ← Measure.map_map (measurable_coarsenJoint _ _ _) (measurable_jointObs _ _ _),
      (hp.joint_law k γ hu huL).2]
    exact ((withDensity_absolutelyContinuous _ _).map (measurable_coarsenJoint _ _ _)).trans
      (qmp_coarsenJoint (p.N k) r p.L).2
  exact (Measure.withDensity_rnDeriv_eq _ _ hac).symm

end Valid

/-! ### The angular cap at the coarse endpoint -/

/-- The power arithmetic of the coarse ceiling. -/
theorem coarse_ceiling_le {N F f S u τ₀ : ℝ} (hN : 1 < N) (h2 : 2 ≤ N ^ τ₀) :
    2 * (ENNReal.ofReal (N ^ (-F - S * u + τ₀)) / ENNReal.ofReal (N ^ (-F - τ₀))) *
        ENNReal.ofReal (N ^ (-f + τ₀)) ≤
      ENNReal.ofReal (N ^ (-f - S * u + 4 * τ₀)) := by
  have hN0 : 0 < N := lt_trans zero_lt_one hN
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hN0 _),
    ← Real.rpow_sub hN0, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hsplit : N ^ (-f - S * u + 4 * τ₀) =
      N ^ τ₀ * (N ^ (-F - S * u + τ₀ - (-F - τ₀)) * N ^ (-f + τ₀)) := by
    rw [← Real.rpow_add hN0, ← Real.rpow_add hN0]
    congr 1
    ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (by positivity)


section Angular

variable {p : Data}

/-- One world, one sample: the coarse angular exceptional mass is charged to the fine
angular and pure exceptional masses and to the coarse pure exceptional mass. -/
theorem Data.Valid.coarse_angular_world (hp : p.Valid) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ p.L)
    (k : ℕ) (γ : Fin (p.W k)) {u : ℝ} (hu : 0 < u) (huL : u ≤ p.η * p.L)
    {τ₀ : ℝ} (h2 : 2 ≤ p.N k ^ τ₀) :
    p.sel k γ {q | ENNReal.ofReal (p.N k ^ (-p.f r - p.S * u + 4 * τ₀)) <
        p.coarseJoint r k γ u (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) q)} ≤
      2 * (p.sel k γ {q | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
            p.G k γ u (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) q)} +
          p.sel k γ {q | p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q) <
              ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀)) ∨
            ENNReal.ofReal (p.N k ^ (-p.f p.L + τ₀)) <
              p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q)}) +
        p.sel k γ {q | p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q) <
            ENNReal.ofReal (p.N k ^ (-p.f r - τ₀)) ∨
          ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
            p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q)} := by
  have := hp.sel_finite k γ
  have hN1 : 1 ≤ p.N k := le_trans (by norm_num) (hp.N_ge k)
  have hN : 1 < p.N k := lt_of_lt_of_le (by norm_num) (hp.N_ge k)
  have hN0 : 0 < p.N k := lt_trans zero_lt_one hN
  set oL := obs (p.B k γ) (δ (p.N k) p.L) with hoL
  set a := angLabel (δ (p.N k) u) with ha
  set q := Submission.Lib.K4Homogenization.coarsenObservation (p.N k) r p.L with hq
  have hjL : (fun z => (oL z, a z)) = jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) := rfl
  have hor : (fun z => q (oL z)) = obs (p.B k γ) (δ (p.N k) r) := by
    funext z
    exact (obs_coarsen _ hN1 hrL z).symm
  have hjr : (fun z => (q (oL z), a z)) = jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) := by
    funext z
    exact (jointObs_coarsen _ _ hN1 hrL z).symm
  obtain ⟨hgLm, hgL⟩ := hp.pure_law (hp.L_pos.le) le_rfl k γ
  obtain ⟨hgrm, hgr⟩ := hp.pure_law hr hrL k γ
  obtain ⟨hGLm, hGL⟩ := hp.joint_law k γ hu huL
  have hGr := hp.coarse_joint_law hrL k γ hu huL
  have hmain := angular_coarsening_mass (p.sel k γ) (volume.prod Measure.count)
    (Measure.count : Measure (Fin 2 → ℤ)) oL (measurable_obs _ _) a (measurable_angLabel _)
    q (Submission.Lib.K4Homogenization.measurable_coarsenObservation _ _ _)
    (p.g k γ p.L) (p.g k γ r) (p.G k γ u) (p.coarseJoint r k γ u)
    hgLm hgrm hGLm (Measure.measurable_rnDeriv _ _) hgL (by rw [hjL]; exact hGL)
    (by rw [hor]; exact hgr) (by rw [hjr]; exact hGr)
    (ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)))
    (ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀)))
    (ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)))
    (by simpa using Real.rpow_pos_of_pos hN0 _) ENNReal.ofReal_ne_top
  have hceil := coarse_ceiling_le (F := p.f p.L) (f := p.f r) (S := p.S) (u := u) hN h2
  calc p.sel k γ {q' | ENNReal.ofReal (p.N k ^ (-p.f r - p.S * u + 4 * τ₀)) <
          p.coarseJoint r k γ u (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) q')}
      ≤ p.sel k γ {z | 2 * (ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) /
            ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀))) *
            ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
          p.coarseJoint r k γ u (q (oL z), a z)} := by
        apply measure_mono
        intro z hz
        simp only [mem_ofPred_eq] at hz ⊢
        rw [← hjr] at hz
        exact lt_of_le_of_lt hceil hz
    _ ≤ 2 * p.sel k γ {z | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
            p.G k γ u (oL z, a z) ∨
          p.g k γ p.L (oL z) < ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀))} +
        p.sel k γ {z | ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
          p.g k γ r (q (oL z))} := hmain
    _ ≤ _ := by
        have h1 : p.sel k γ {z | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
              p.G k γ u (oL z, a z) ∨
            p.g k γ p.L (oL z) < ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀))} ≤
            p.sel k γ {z | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
                p.G k γ u (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) z)} +
              p.sel k γ {z | p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) z) <
                  ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀)) ∨
                ENNReal.ofReal (p.N k ^ (-p.f p.L + τ₀)) <
                  p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) z)} := by
          refine le_trans (measure_mono ?_) (measure_union_le _ _)
          intro z hz
          rcases hz with hz | hz
          · exact Or.inl hz
          · exact Or.inr (Or.inl hz)
        have h2' : p.sel k γ {z | ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
              p.g k γ r (q (oL z))} ≤
            p.sel k γ {z | p.g k γ r (obs (p.B k γ) (δ (p.N k) r) z) <
                ENNReal.ofReal (p.N k ^ (-p.f r - τ₀)) ∨
              ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
                p.g k γ r (obs (p.B k γ) (δ (p.N k) r) z)} := by
          apply measure_mono
          intro z hz
          right
          have hz' : ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) < p.g k γ r (q (oL z)) := hz
          rw [← hor]
          exact hz'
        exact add_le_add (mul_le_mul_right h1 2) h2'

end Angular

section Assembly

variable {p : Data}

theorem Data.Valid.N_tendsto (hp : p.Valid) : Tendsto p.N atTop atTop := hp.2.1

theorem Data.Valid.η_pos (hp : p.Valid) : 0 < p.η := hp.2.2.2.2.2.2.2.1

theorem Data.Valid.typical (hp : p.Valid) {r τ : ℝ} (hr : 0 ≤ r) (hrL : r ≤ p.L) (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∑ γ, ENNReal.ofReal (p.ω k γ) * p.sel k γ
        {q | p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q) <
            ENNReal.ofReal (p.N k ^ (-p.f r - τ)) ∨
          ENNReal.ofReal (p.N k ^ (-p.f r + τ)) <
            p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q)}) ≤ ENNReal.ofReal (p.N k ^ (-c)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, htyp, _⟩ := hp
  exact htyp r τ hr hrL hτ

theorem Data.Valid.angular (hp : p.Valid) {u τ : ℝ} (hu : 0 < u) (huL : u ≤ p.η * p.L)
    (hτ : 0 < τ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop,
      (∑ γ, ENNReal.ofReal (p.ω k γ) * p.sel k γ
        {q | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ)) <
          p.G k γ u (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) q)}) ≤
        ENNReal.ofReal (p.N k ^ (-c)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hang⟩ := hp
  exact hang u τ hu huL hτ

/-- Large powers of the resolution eventually exceed any constant. -/
theorem Data.Valid.eventually_rpow_ge (hp : p.Valid) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ k in atTop, C ≤ p.N k ^ a :=
  ((tendsto_rpow_atTop ha).comp hp.N_tendsto).eventually_ge_atTop C

/-- The angular cap of the coarsened problem (paper Lemma 2.9 with the weighted sum). -/
theorem Data.Valid.coarse_angular (hp : p.Valid) {r : ℝ} (hr : 0 ≤ r) (hrL : r ≤ p.L) :
    ∀ u τ : ℝ, 0 < u → u ≤ p.η * r → 0 < τ → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop, (∑ γ, ENNReal.ofReal (p.ω k γ) * p.sel k γ
        {q | ENNReal.ofReal (p.N k ^ (-p.f r - p.S * u + τ)) <
          p.coarseJoint r k γ u (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) q)}) ≤
        ENNReal.ofReal (p.N k ^ (-c)) := by
  intro u τ hu hur hτ
  have huL : u ≤ p.η * p.L := hur.trans (mul_le_mul_of_nonneg_left hrL hp.η_pos.le)
  set τ₀ := τ / 4 with hτ₀
  have hτ₀pos : 0 < τ₀ := by positivity
  obtain ⟨c₁, hc₁, h₁⟩ := hp.angular hu huL hτ₀pos
  obtain ⟨c₂, hc₂, h₂⟩ := hp.typical hp.L_pos.le le_rfl hτ₀pos
  obtain ⟨c₃, hc₃, h₃⟩ := hp.typical hr hrL hτ₀pos
  set c₀ := min c₁ (min c₂ c₃) with hc₀
  have hc₀pos : 0 < c₀ := lt_min hc₁ (lt_min hc₂ hc₃)
  refine ⟨c₀ / 2, by positivity, ?_⟩
  filter_upwards [h₁, h₂, h₃, hp.eventually_rpow_ge hτ₀pos 2,
    hp.eventually_rpow_ge (half_pos hc₀pos) 5] with k hk1 hk2 hk3 hk4 hk5
  have hN : 1 < p.N k := lt_of_lt_of_le (by norm_num) (hp.N_ge k)
  have hN0 : 0 < p.N k := lt_trans zero_lt_one hN
  have hexp : -p.f r - p.S * u + τ = -p.f r - p.S * u + 4 * τ₀ := by rw [hτ₀]; ring
  have hmono : ∀ c, c₀ ≤ c → ENNReal.ofReal (p.N k ^ (-c)) ≤ ENNReal.ofReal (p.N k ^ (-c₀)) :=
    fun c hc => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le hN.le (by linarith))
  calc (∑ γ, ENNReal.ofReal (p.ω k γ) * p.sel k γ
        {q | ENNReal.ofReal (p.N k ^ (-p.f r - p.S * u + τ)) <
          p.coarseJoint r k γ u (jointObs (p.B k γ) (δ (p.N k) r) (δ (p.N k) u) q)})
      ≤ ∑ γ, ENNReal.ofReal (p.ω k γ) *
          (2 * (p.sel k γ {q | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
                p.G k γ u (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) q)} +
              p.sel k γ {q | p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q) <
                  ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀)) ∨
                ENNReal.ofReal (p.N k ^ (-p.f p.L + τ₀)) <
                  p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q)}) +
            p.sel k γ {q | p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q) <
                ENNReal.ofReal (p.N k ^ (-p.f r - τ₀)) ∨
              ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
                p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q)}) := by
        apply Finset.sum_le_sum
        intro γ _
        rw [hexp]
        exact mul_le_mul_right (hp.coarse_angular_world hr hrL k γ hu huL hk4) _
    _ = 2 * (∑ γ, ENNReal.ofReal (p.ω k γ) *
            p.sel k γ {q | ENNReal.ofReal (p.N k ^ (-p.f p.L - p.S * u + τ₀)) <
              p.G k γ u (jointObs (p.B k γ) (δ (p.N k) p.L) (δ (p.N k) u) q)}) +
        2 * (∑ γ, ENNReal.ofReal (p.ω k γ) *
            p.sel k γ {q | p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q) <
                ENNReal.ofReal (p.N k ^ (-p.f p.L - τ₀)) ∨
              ENNReal.ofReal (p.N k ^ (-p.f p.L + τ₀)) <
                p.g k γ p.L (obs (p.B k γ) (δ (p.N k) p.L) q)}) +
        (∑ γ, ENNReal.ofReal (p.ω k γ) *
            p.sel k γ {q | p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q) <
                ENNReal.ofReal (p.N k ^ (-p.f r - τ₀)) ∨
              ENNReal.ofReal (p.N k ^ (-p.f r + τ₀)) <
                p.g k γ r (obs (p.B k γ) (δ (p.N k) r) q)}) := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        congr 1
        · apply Finset.sum_congr rfl; intro γ _; ring
        · apply Finset.sum_congr rfl; intro γ _; ring
    _ ≤ 2 * ENNReal.ofReal (p.N k ^ (-c₁)) + 2 * ENNReal.ofReal (p.N k ^ (-c₂)) +
        ENNReal.ofReal (p.N k ^ (-c₃)) := by
        gcongr
    _ ≤ 2 * ENNReal.ofReal (p.N k ^ (-c₀)) + 2 * ENNReal.ofReal (p.N k ^ (-c₀)) +
        ENNReal.ofReal (p.N k ^ (-c₀)) := by
        exact add_le_add (add_le_add (mul_le_mul_right (hmono c₁ (min_le_left _ _)) 2)
          (mul_le_mul_right (hmono c₂ ((min_le_right _ _).trans (min_le_left _ _))) 2))
          (hmono c₃ ((min_le_right _ _).trans (min_le_right _ _)))
    _ = ENNReal.ofReal (5 * p.N k ^ (-c₀)) := by
        rw [ENNReal.ofReal_mul (by norm_num)]
        rw [show (5 : ℝ) = 2 + 2 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num),
          ENNReal.ofReal_add (by norm_num) (by norm_num)]
        simp only [ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
        ring
    _ ≤ ENNReal.ofReal (p.N k ^ (-(c₀ / 2))) := by
        apply ENNReal.ofReal_le_ofReal
        have hsplit : p.N k ^ (-(c₀ / 2)) = p.N k ^ (c₀ / 2) * p.N k ^ (-c₀) := by
          rw [← Real.rpow_add hN0]; congr 1; ring
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hk5 (by positivity)

/-- **Coarsening.**  A valid problem coarsened to an endpoint `0 < r ≤ L`, with a terminal
cap `D` on `[0, r]`, is again a valid problem with the same parameters `S, η`. -/
theorem Data.Valid.coarsen (hp : p.Valid) {r D : ℝ} (hr : 0 < r) (hrL : r ≤ p.L)
    (hD : 0 < D) (hD1 : D < 1)
    (hcap : ∀ x : ℝ, 0 ≤ x → x ≤ r → p.f r - p.f x ≤ D * (r - x)) :
    (p.coarsen r D).Valid := by
  have hang := hp.coarse_angular hr.le hrL
  have hlaw := fun k γ u (hu : 0 < u) (hur : u ≤ p.η * r) =>
    hp.coarse_joint_law hrL k γ hu (hur.trans (mul_le_mul_of_nonneg_left hrL hp.η_pos.le))
  obtain ⟨hN, hNt, hK, _, _, _, hS, hη, htemp, hg, _, hprof, htyp, _, _⟩ := hp
  refine ⟨hN, hNt, hK, hr, hD, hD1, hS, hη, htemp, ?_, ?_, ?_, ?_, hcap, ?_⟩
  · intro k γ s hs hsr
    exact hg k γ s hs (hsr.trans hrL)
  · intro k γ u hu hur
    exact ⟨Measure.measurable_rnDeriv _ _, hlaw k γ u hu hur⟩
  · intro a b ha hab hb
    exact hprof a b ha hab (hb.trans hrL)
  · intro s τ hs hsr hτ
    exact htyp s τ hs (hsr.trans hrL) hτ
  · exact hang

end Assembly


end Submission.Obl.k4_finite_width_path_realization
