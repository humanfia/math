import Submission.ProductionMorseSaddleGeometryExistence

/-!
# The saddle frame band-splice reduction

The committed residual of the production saddle frontier is the single
topology-conditional `ZMod 2` equation on the three actual chronological
orbit frame classes,

`Vafter.orbitFrameClass Ohat =
  Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1`,

packaged at family level as `ProductionMorseSaddleTopologyFrameSupplies`.

This file reduces that residual to its honest geometric core, the *band
splice*: through a saddle event the after-orbit is the band sum of the two
before-orbits, its frame loop decomposes into two exterior arcs and two
band arcs, the exterior arcs are conjugate transports of the before
exterior arcs, and the difference of classes collapses to the class of one
explicit *band comparison loop* — the frame loop around the boundary of
the saddle band, which encircles the critical point exactly once and hence
has stable class `1` (the half-twist of Pontryagin's Theorem 20).

Three layers are proved:

* **Loop-path calculus.**  `pathLoopClassZ2` extends the stable free-loop
  invariant `loopClassZ2` to loop paths based at an arbitrary point of
  `SOGroup m`, with its concatenation calculus: homotopy invariance,
  additivity for same-based concatenation, conjugation invariance (via one
  explicit three-piece deformation), and cyclic rotation.  The calculus is
  packaged on `Path.Homotopic.Quotient`, where Mathlib's groupoid simp
  lemmas make reassociation automatic.

* **The abstract band-splice collapse** `quotLoopClassZ2_band_splice`:
  if a loop decomposes as `A₁ ∙ B₁ ∙ A₂ ∙ B₂` with `A₁`, `A₂` connector
  conjugates of `E₁`, `E₂`, then its class equals the classes of the two
  spliced loops `E₁ ∙ L₁`, `E₂ ∙ L₂` plus the class of the band
  comparison loop; every connector correction cancels.

* **The calibrated residual.**  `SaddleFrameBandSpliceData` records the
  geometric decomposition and the single local input `band_class = 1`;
  `SaddleFrameBandSpliceData.frame_splice` derives the committed equation,
  and `productionMorseSaddleTopologyFrameSupplies_of_frameBandInputs`
  closes the committed family residual from the family of band data.  The
  converse `SaddleFrameBandSpliceData.ofFrameSplice` shows the reduction
  is exactly calibrated: no strength is lost.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000

noncomputable section

open InnerProductSpace
open scoped unitInterval

namespace Submission

/-! ## Free-loop classes of loop paths at an arbitrary base -/

variable {m : ℕ}

/-- A loop path in `SOGroup m` is closed as a continuous map. -/
theorem pathLoop_closed {x : SOGroup m} (α : Path x x) :
    α.toContinuousMap 0 = α.toContinuousMap 1 := by
  show α 0 = α 1
  rw [α.source, α.target]

/-- The stable free-loop `ZMod 2` class of a loop path based at an
arbitrary point of `SOGroup m`. -/
def pathLoopClassZ2 {x : SOGroup m} (α : Path x x) : ZMod 2 :=
  loopClassZ2 α.toContinuousMap (pathLoop_closed α)

/-- Path homotopy invariance of the loop-path class. -/
theorem pathLoopClassZ2_congr {x : SOGroup m} {α β : Path x x}
    (h : α.Homotopic β) :
    pathLoopClassZ2 α = pathLoopClassZ2 β := by
  obtain ⟨H⟩ := h
  refine loopClassZ2_congr (pathLoop_closed α) (pathLoop_closed β)
    H.toHomotopy (fun s => ?_)
  show H (s, 0) = H (s, 1)
  rw [H.source, H.target]

/-- The class of the constant loop path vanishes. -/
theorem pathLoopClassZ2_refl (x : SOGroup m) :
    pathLoopClassZ2 (Path.refl x) = 0 := by
  unfold pathLoopClassZ2
  rw [loopClassZ2_congr_fun (pathLoop_closed (Path.refl x)) rfl
    (by ext t; rfl :
      (Path.refl x).toContinuousMap = ContinuousMap.const I x)]
  exact loopClassZ2_const x

/-- The class of the reversed loop path. -/
theorem pathLoopClassZ2_symm {x : SOGroup m} (α : Path x x) :
    pathLoopClassZ2 α.symm = pathLoopClassZ2 α := by
  unfold pathLoopClassZ2
  rw [loopClassZ2_congr_fun (pathLoop_closed α.symm)
    (reverseLoop_closed (pathLoop_closed α))
    (by ext t; rfl :
      α.symm.toContinuousMap = reverseLoop α.toContinuousMap)]
  exact loopClassZ2_reverse α.toContinuousMap (pathLoop_closed α)

/-- Based concatenation is additive at the level of `basedClassZ2`. -/
theorem basedClassZ2_trans (α β : Path (1 : SOGroup m) 1) :
    basedClassZ2 (α.trans β) = basedClassZ2 α + basedClassZ2 β := by
  have h := pathMul_homotopic_trans β α
  calc
    basedClassZ2 (α.trans β) = basedClassZ2 (pathMul β α) :=
      (basedClassZ2_homotopic h).symm
    _ = basedClassZ2 β + basedClassZ2 α := basedClassZ2_mul β α
    _ = basedClassZ2 α + basedClassZ2 β := add_comm _ _

/-- Right-translation to the identity is compatible with same-based
concatenation. -/
theorem freeToBased_pathTrans {x : SOGroup m} (α β : Path x x) :
    freeToBased (α.trans β).toContinuousMap
        (pathLoop_closed (α.trans β)) =
      (freeToBased α.toContinuousMap (pathLoop_closed α)).trans
        (freeToBased β.toContinuousMap (pathLoop_closed β)) := by
  apply Path.ext
  funext t
  show (α.trans β) t * ((α.trans β) 0)⁻¹ = _
  rw [(α.trans β).source, Path.trans_apply, Path.trans_apply]
  split_ifs with h
  · show α ⟨2 * (t : ℝ), _⟩ * x⁻¹ = α ⟨2 * (t : ℝ), _⟩ * (α 0)⁻¹
    rw [α.source]
  · show β ⟨2 * (t : ℝ) - 1, _⟩ * x⁻¹ =
      β ⟨2 * (t : ℝ) - 1, _⟩ * (β 0)⁻¹
    rw [β.source]

/-- Additivity of the loop-path class under same-based concatenation. -/
theorem pathLoopClassZ2_trans {x : SOGroup m} (α β : Path x x) :
    pathLoopClassZ2 (α.trans β) =
      pathLoopClassZ2 α + pathLoopClassZ2 β := by
  unfold pathLoopClassZ2 loopClassZ2
  rw [freeToBased_pathTrans, basedClassZ2_trans]

/-- The class of a translated free loop. -/
theorem pathLoopClassZ2_freeToBased (γ : C(I, SOGroup m))
    (hγ : γ 0 = γ 1) :
    pathLoopClassZ2 (freeToBased γ hγ) = loopClassZ2 γ hγ := by
  unfold pathLoopClassZ2
  rw [loopClassZ2_toContinuousMap]
  rfl

/-! ### Conjugation invariance

The conjugating path is retracted by an explicit three-piece deformation.
Every stage is a closed free loop whose moving basepoint travels along the
conjugator, so no based bookkeeping is required. -/

private theorem projIcc_unit_coe {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one v : I) : ℝ) = v := by
  rw [Set.coe_projIcc, min_eq_right h1, max_eq_right h0]

/-- Conjugation invariance of the loop-path class. -/
theorem pathLoopClassZ2_conj {x y : SOGroup m}
    (c : Path x y) (α : Path y y) :
    pathLoopClassZ2 ((c.trans α).trans c.symm) = pathLoopClassZ2 α := by
  classical
  let f : I × I → SOGroup m := fun q =>
    if (q.2 : ℝ) ≤ 1 / 4 then
      c (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((q.1 : ℝ) + 4 * (q.2 : ℝ) * (1 - (q.1 : ℝ))))
    else if (q.2 : ℝ) ≤ 1 / 2 then
      α (Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (q.2 : ℝ) - 1))
    else
      c (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((q.1 : ℝ) + (2 - 2 * (q.2 : ℝ)) * (1 - (q.1 : ℝ))))
  have hcont1 : Continuous fun q : I × I => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hcont2 : Continuous fun q : I × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hcontc₁ : Continuous fun q : I × I =>
      c (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((q.1 : ℝ) + 4 * (q.2 : ℝ) * (1 - (q.1 : ℝ)))) :=
    c.continuous.comp (continuous_projIcc.comp
      (hcont1.add ((continuous_const.mul hcont2).mul
        (continuous_const.sub hcont1))))
  have hcontα : Continuous fun q : I × I =>
      α (Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (q.2 : ℝ) - 1)) :=
    α.continuous.comp (continuous_projIcc.comp
      ((continuous_const.mul hcont2).sub continuous_const))
  have hcontc₂ : Continuous fun q : I × I =>
      c (Set.projIcc (0 : ℝ) 1 zero_le_one
        ((q.1 : ℝ) + (2 - 2 * (q.2 : ℝ)) * (1 - (q.1 : ℝ)))) :=
    c.continuous.comp (continuous_projIcc.comp
      (hcont1.add ((continuous_const.sub
        (continuous_const.mul hcont2)).mul
          (continuous_const.sub hcont1))))
  have hinner : Continuous fun q : I × I =>
      if (q.2 : ℝ) ≤ 1 / 2 then
        α (Set.projIcc (0 : ℝ) 1 zero_le_one (4 * (q.2 : ℝ) - 1))
      else
        c (Set.projIcc (0 : ℝ) 1 zero_le_one
          ((q.1 : ℝ) + (2 - 2 * (q.2 : ℝ)) * (1 - (q.1 : ℝ)))) := by
    refine Continuous.if_le hcontα hcontc₂ hcont2 continuous_const ?_
    intro q hq
    have h1 : (4 * (q.2 : ℝ) - 1) = 1 := by rw [hq]; norm_num
    have h2 : ((q.1 : ℝ) + (2 - 2 * (q.2 : ℝ)) * (1 - (q.1 : ℝ))) = 1 := by
      rw [hq]; ring
    rw [h1, h2, Set.projIcc_right]
    show α 1 = c 1
    rw [α.target, c.target]
  have hf : Continuous f := by
    refine Continuous.if_le hcontc₁ hinner hcont2 continuous_const ?_
    intro q hq
    have h1 : ((q.1 : ℝ) + 4 * (q.2 : ℝ) * (1 - (q.1 : ℝ))) = 1 := by
      rw [hq]; ring
    have hle : (q.2 : ℝ) ≤ 1 / 2 := by rw [hq]; norm_num
    have h2 : (4 * (q.2 : ℝ) - 1) = 0 := by rw [hq]; norm_num
    rw [h1, ite_eq_left hle, h2, Set.projIcc_right, Set.projIcc_left]
    show c 1 = α 0
    rw [α.source, c.target]
  have hzero : ∀ t : I,
      f (0, t) = ((c.trans α).trans c.symm).toContinuousMap t := by
    intro t
    show f (0, t) = ((c.trans α).trans c.symm) t
    have ht0 : (t : ℝ) ≥ 0 := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [f]
    rw [Path.trans_apply]
    by_cases h4 : (t : ℝ) ≤ 1 / 4
    · have hhalf : (t : ℝ) ≤ 1 / 2 := le_trans h4 (by norm_num)
      rw [ite_eq_left h4, dite_eq_left hhalf, Path.trans_apply]
      have hhalf' : (2 * (t : ℝ)) ≤ 1 / 2 := by linarith
      rw [dite_eq_left hhalf']
      apply congrArg
      apply Subtype.ext
      show ((Set.projIcc (0 : ℝ) 1 zero_le_one
        (((0 : I) : ℝ) + 4 * (t : ℝ) * (1 - ((0 : I) : ℝ))) : I) : ℝ) =
          2 * (2 * (t : ℝ))
      rw [projIcc_unit_coe (by simp; nlinarith) (by simp; nlinarith)]
      simp
      ring
    · by_cases hhalf : (t : ℝ) ≤ 1 / 2
      · rw [ite_eq_right h4, ite_eq_left hhalf, dite_eq_left hhalf, Path.trans_apply]
        have hhalf' : ¬ (2 * (t : ℝ)) ≤ 1 / 2 := by
          intro hcon
          exact h4 (by linarith)
        rw [dite_eq_right hhalf']
        apply congrArg
        apply Subtype.ext
        show ((Set.projIcc (0 : ℝ) 1 zero_le_one
          (4 * (t : ℝ) - 1) : I) : ℝ) = 2 * (2 * (t : ℝ)) - 1
        rw [projIcc_unit_coe (by linarith [not_le.mp h4]) (by linarith)]
        ring
      · rw [ite_eq_right h4, ite_eq_right hhalf, dite_eq_right hhalf]
        show c _ = c (unitInterval.symm _)
        apply congrArg
        apply Subtype.ext
        show ((Set.projIcc (0 : ℝ) 1 zero_le_one
          (((0 : I) : ℝ) + (2 - 2 * (t : ℝ)) * (1 - ((0 : I) : ℝ))) : I) : ℝ) =
            1 - (2 * (t : ℝ) - 1)
        have hhalf' := not_le.mp hhalf
        rw [projIcc_unit_coe (by simp; nlinarith) (by simp; nlinarith)]
        simp
        ring
  have hone : ∀ t : I,
      f (1, t) =
        (((Path.refl y).trans α).trans (Path.refl y)).toContinuousMap t := by
    intro t
    show f (1, t) = (((Path.refl y).trans α).trans (Path.refl y)) t
    have ht0 : (t : ℝ) ≥ 0 := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    simp only [f]
    rw [Path.trans_apply]
    by_cases h4 : (t : ℝ) ≤ 1 / 4
    · have hhalf : (t : ℝ) ≤ 1 / 2 := le_trans h4 (by norm_num)
      rw [ite_eq_left h4, dite_eq_left hhalf, Path.trans_apply]
      have hhalf' : (2 * (t : ℝ)) ≤ 1 / 2 := by linarith
      rw [dite_eq_left hhalf']
      show c _ = y
      have harg : (((1 : I) : ℝ) + 4 * (t : ℝ) * (1 - ((1 : I) : ℝ))) = 1 := by
        simp
      rw [harg, Set.projIcc_right]
      exact c.target
    · by_cases hhalf : (t : ℝ) ≤ 1 / 2
      · rw [ite_eq_right h4, ite_eq_left hhalf, dite_eq_left hhalf, Path.trans_apply]
        have hhalf' : ¬ (2 * (t : ℝ)) ≤ 1 / 2 := by
          intro hcon
          exact h4 (by linarith)
        rw [dite_eq_right hhalf']
        apply congrArg
        apply Subtype.ext
        show ((Set.projIcc (0 : ℝ) 1 zero_le_one
          (4 * (t : ℝ) - 1) : I) : ℝ) = 2 * (2 * (t : ℝ)) - 1
        rw [projIcc_unit_coe (by linarith [not_le.mp h4]) (by linarith)]
        ring
      · rw [ite_eq_right h4, ite_eq_right hhalf, dite_eq_right hhalf]
        show c _ = y
        have harg :
            (((1 : I) : ℝ) + (2 - 2 * (t : ℝ)) * (1 - ((1 : I) : ℝ))) = 1 := by
          simp
        rw [harg, Set.projIcc_right]
        exact c.target
  have hclosed : ∀ s : I, f (s, 0) = f (s, 1) := by
    intro s
    simp only [f]
    have h0le : ((0 : I) : ℝ) ≤ 1 / 4 := by norm_num
    have h1nle : ¬ ((1 : I) : ℝ) ≤ 1 / 4 := by norm_num
    have h1nle' : ¬ ((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    rw [ite_eq_left h0le, ite_eq_right h1nle, ite_eq_right h1nle']
    apply congrArg
    apply Subtype.ext
    have hs0 : (s : ℝ) ≥ 0 := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have e1 : ((s : ℝ) + 4 * ((0 : I) : ℝ) * (1 - (s : ℝ))) = (s : ℝ) := by
      simp
    have e2 : ((s : ℝ) + (2 - 2 * ((1 : I) : ℝ)) * (1 - (s : ℝ))) = (s : ℝ) := by
      simp
    rw [e1, e2]
  let H : ContinuousMap.Homotopy
      ((c.trans α).trans c.symm).toContinuousMap
      (((Path.refl y).trans α).trans (Path.refl y)).toContinuousMap :=
    { toContinuousMap := ⟨f, hf⟩
      map_zero_left := hzero
      map_one_left := hone }
  have hstep : pathLoopClassZ2 ((c.trans α).trans c.symm) =
      pathLoopClassZ2 (((Path.refl y).trans α).trans (Path.refl y)) := by
    unfold pathLoopClassZ2
    exact loopClassZ2_congr _ _ H hclosed
  rw [hstep]
  apply pathLoopClassZ2_congr
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans α)

/-! ### The quotient-level calculus -/

/-- The loop-path class descended to the path-homotopy quotient. -/
def quotLoopClassZ2 {x : SOGroup m} :
    Path.Homotopic.Quotient x x → ZMod 2 :=
  Quotient.lift pathLoopClassZ2 fun _ _ h => pathLoopClassZ2_congr h

@[simp] theorem quotLoopClassZ2_mk {x : SOGroup m} (α : Path x x) :
    quotLoopClassZ2 (Path.Homotopic.Quotient.mk α) = pathLoopClassZ2 α :=
  rfl

theorem quotLoopClassZ2_refl (x : SOGroup m) :
    quotLoopClassZ2 (Path.Homotopic.Quotient.refl x) = 0 :=
  pathLoopClassZ2_refl x

theorem quotLoopClassZ2_trans {x : SOGroup m}
    (p q : Path.Homotopic.Quotient x x) :
    quotLoopClassZ2 (p.trans q) =
      quotLoopClassZ2 p + quotLoopClassZ2 q := by
  induction p using Path.Homotopic.Quotient.ind with | mk a =>
  induction q using Path.Homotopic.Quotient.ind with | mk b =>
  rw [← Path.Homotopic.Quotient.mk_trans]
  exact pathLoopClassZ2_trans a b

theorem quotLoopClassZ2_symm {x : SOGroup m}
    (p : Path.Homotopic.Quotient x x) :
    quotLoopClassZ2 p.symm = quotLoopClassZ2 p := by
  induction p using Path.Homotopic.Quotient.ind with | mk a =>
  rw [← Path.Homotopic.Quotient.mk_symm]
  exact pathLoopClassZ2_symm a

theorem quotLoopClassZ2_conj {x y : SOGroup m}
    (c : Path.Homotopic.Quotient x y)
    (p : Path.Homotopic.Quotient y y) :
    quotLoopClassZ2 ((c.trans p).trans c.symm) = quotLoopClassZ2 p := by
  induction c using Path.Homotopic.Quotient.ind with | mk a =>
  induction p using Path.Homotopic.Quotient.ind with | mk b =>
  rw [← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  exact pathLoopClassZ2_conj a b

private theorem quot_trans_symm_cancel {X : Type*} [TopologicalSpace X]
    {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (p : Path.Homotopic.Quotient x z) :
    γ.trans (γ.symm.trans p) = p := by
  rw [← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

private theorem quot_symm_trans_cancel {X : Type*} [TopologicalSpace X]
    {x y z : X} (γ : Path.Homotopic.Quotient x y)
    (p : Path.Homotopic.Quotient y z) :
    γ.symm.trans (γ.trans p) = p := by
  rw [← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- Cyclic rotation invariance of the loop class. -/
theorem quotLoopClassZ2_comm {x y : SOGroup m}
    (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y x) :
    quotLoopClassZ2 (p.trans q) = quotLoopClassZ2 (q.trans p) := by
  have h := quotLoopClassZ2_conj q (p.trans q)
  calc
    quotLoopClassZ2 (p.trans q) =
        quotLoopClassZ2 ((q.trans (p.trans q)).trans q.symm) := h.symm
    _ = quotLoopClassZ2 (q.trans p) := by
      congr 1
      rw [Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.trans_refl]

/-! ## The abstract band-splice collapse -/

/-- **Band-splice collapse.**  If the after-loop decomposes into two
exterior arcs and two band arcs, and each exterior arc is the connector
conjugate of a before exterior arc, then its class equals the sum of the
classes of the two spliced before loops plus the class of the band
comparison loop; every connector correction cancels. -/
theorem quotLoopClassZ2_band_splice
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : SOGroup m}
    (A₁ : Path.Homotopic.Quotient a₀ a₁)
    (B₁ : Path.Homotopic.Quotient a₁ a₂)
    (A₂ : Path.Homotopic.Quotient a₂ a₃)
    (B₂ : Path.Homotopic.Quotient a₃ a₀)
    (E₁ : Path.Homotopic.Quotient b₀ b₁)
    (L₁ : Path.Homotopic.Quotient b₁ b₀)
    (E₂ : Path.Homotopic.Quotient b₂ b₃)
    (L₂ : Path.Homotopic.Quotient b₃ b₂)
    (c₀ : Path.Homotopic.Quotient b₀ a₀)
    (c₁ : Path.Homotopic.Quotient b₁ a₁)
    (c₂ : Path.Homotopic.Quotient b₂ a₂)
    (c₃ : Path.Homotopic.Quotient b₃ a₃)
    (hA₁ : A₁ = (c₀.symm.trans E₁).trans c₁)
    (hA₂ : A₂ = (c₂.symm.trans E₂).trans c₃) :
    quotLoopClassZ2 ((A₁.trans B₁).trans (A₂.trans B₂)) =
      quotLoopClassZ2 (E₁.trans L₁) + quotLoopClassZ2 (E₂.trans L₂) +
        quotLoopClassZ2
          (((L₁.symm.trans c₁).trans (B₁.trans c₂.symm)).trans
            ((L₂.symm.trans c₃).trans (B₂.trans c₀.symm))) := by
  subst hA₁ hA₂
  set R : Path.Homotopic.Quotient b₀ b₂ :=
    (L₁.symm.trans c₁).trans (B₁.trans c₂.symm) with hR
  set S : Path.Homotopic.Quotient b₂ b₀ :=
    (L₂.symm.trans c₃).trans (B₂.trans c₀.symm) with hS
  have hsplit :
      ((((c₀.symm.trans E₁).trans c₁).trans B₁).trans
          ((((c₂.symm.trans E₂).trans c₃)).trans B₂)) =
        c₀.symm.trans
          ((E₁.trans L₁).trans
            (R.trans ((E₂.trans L₂).trans (S.trans c₀)))) := by
    rw [hR, hS]
    simp only [Path.Homotopic.Quotient.trans_assoc,
      quot_trans_symm_cancel,
      Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [hsplit, quotLoopClassZ2_comm]
  have htail :
      ((E₁.trans L₁).trans
          (R.trans ((E₂.trans L₂).trans (S.trans c₀)))).trans c₀.symm =
        (E₁.trans L₁).trans (R.trans ((E₂.trans L₂).trans S)) := by
    simp only [Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  rw [htail, quotLoopClassZ2_trans]
  have hmid :
      quotLoopClassZ2 (R.trans ((E₂.trans L₂).trans S)) =
        quotLoopClassZ2 (E₂.trans L₂) + quotLoopClassZ2 (R.trans S) := by
    rw [quotLoopClassZ2_comm R ((E₂.trans L₂).trans S),
      Path.Homotopic.Quotient.trans_assoc,
      quotLoopClassZ2_trans, quotLoopClassZ2_comm S R]
  rw [hmid]
  ring

/-! ## Geometric bridge: fiber frame paths

The band data below is stated with abstract `SO` paths.  The following
frame-map machinery is the intended source of those paths: the Gram–Schmidt
frame is a continuous map on the fiber, every fiber path induces a frame
path, the induction respects concatenation, reversal, and path homotopy,
and the frame path of any once-around orbit parametrization computes the
orbit frame class.  A future construction of the residual can therefore
produce the decomposition fields directly from fiber arc decompositions of
the actual chronological orbits. -/

variable {n : ℕ}

/-- The continuous Gram–Schmidt frame map on the fiber of a framed level
set. -/
def FramedLevelSet.frameMapCM (X : FramedLevelSet n) :
    C(↥X.fiber, SOGroup (n + 1)) where
  toFun p :=
    ⟨rowsMatrix (gramSchmidtNormed ℝ
        (frameAt X (p : EuclideanSpace ℝ (Fin (n + 1))))),
      frameMatrix_mem_specialOrthogonalGroup_of_regular X
        (X.fiber_subset_regularSet p.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_frameMatrix_comp X continuous_subtype_val
      (fun p => X.fiber_subset_regularSet p.2)

/-- The frame path along a path of fiber points. -/
def FramedLevelSet.framePath (X : FramedLevelSet n) {p q : ↥X.fiber}
    (γ : Path p q) : Path (X.frameMapCM p) (X.frameMapCM q) :=
  γ.map X.frameMapCM.continuous

/-- Frame paths respect concatenation. -/
theorem FramedLevelSet.framePath_trans (X : FramedLevelSet n)
    {p q r : ↥X.fiber} (γ : Path p q) (δ : Path q r) :
    X.framePath (γ.trans δ) =
      (X.framePath γ).trans (X.framePath δ) :=
  Path.map_trans γ δ X.frameMapCM.continuous

/-- Frame paths respect reversal. -/
theorem FramedLevelSet.framePath_symm (X : FramedLevelSet n)
    {p q : ↥X.fiber} (γ : Path p q) :
    (X.framePath γ).symm = X.framePath γ.symm :=
  Path.map_symm γ X.frameMapCM.continuous

/-- Frame paths respect path homotopy. -/
theorem FramedLevelSet.framePath_homotopic (X : FramedLevelSet n)
    {p q : ↥X.fiber} {γ δ : Path p q} (h : γ.Homotopic δ) :
    (X.framePath γ).Homotopic (X.framePath δ) :=
  h.map X.frameMapCM

/-- The once-around curve of a simple closed orbit parametrization, as a
loop path in the fiber subtype. -/
def SimpleClosedOrbitParam.fiberCurve {X : FramedLevelSet n}
    {V : TamedField X} (P : SimpleClosedOrbitParam X V) :
    Path (⟨P.p, P.hp⟩ : ↥X.fiber) ⟨P.p, P.hp⟩ where
  toFun u := ⟨P.curve u, V.orbit_subset_fiber P.hp (P.curve_mem_orbit u)⟩
  continuous_toFun := Continuous.subtype_mk P.curve.continuous _
  source' := Subtype.ext P.curve_zero
  target' := Subtype.ext (by
    show P.curve 1 = P.p
    rw [← P.curve_closed, P.curve_zero])

/-- The frame path along the once-around fiber curve computes the
intrinsic frame class of the parametrized orbit. -/
theorem SimpleClosedOrbitParam.pathLoopClassZ2_framePath_fiberCurve
    {X : FramedLevelSet n} {V : TamedField X}
    (P : SimpleClosedOrbitParam X V) :
    pathLoopClassZ2 (X.framePath P.fiberCurve) =
      V.fundamentalFrameClass P.hp := by
  have hfun : (X.framePath P.fiberCurve).toContinuousMap =
      P.paramFrameLoop := by
    refine ContinuousMap.ext fun u => Subtype.ext ?_
    show rowsMatrix (gramSchmidtNormed ℝ (frameAt X (P.curve u))) =
      frameLoop X P.realCurve (u : ℝ)
    unfold frameLoop
    rw [P.realCurve_coe]
  unfold pathLoopClassZ2
  rw [loopClassZ2_congr_fun (pathLoop_closed (X.framePath P.fiberCurve))
    P.paramFrameLoop_closed hfun]
  exact P.paramFrameClass_eq_fundamental

/-- The frame path along any once-around parametrization of the orbit of
`O` computes the orbit frame class of `O`. -/
theorem SimpleClosedOrbitParam.pathLoopClassZ2_framePath_of_orbit
    {X : FramedLevelSet n} {V : TamedField X}
    (P : SimpleClosedOrbitParam X V) (O : V.OrbitIndex)
    (hO : V.orbitPoint O ∈ V.orbit P.p) :
    pathLoopClassZ2 (X.framePath P.fiberCurve) =
      V.orbitFrameClass O := by
  rw [P.pathLoopClassZ2_framePath_fiberCurve,
    V.orbitFrameClass_eq_fundamental]
  exact (V.fundamentalFrameClass_eq_of_mem_orbit P.hp hO).symm

/-- **Decomposition source.**  Any fiber loop path that is path-homotopic
to a conjugate of a once-around parametrization of the orbit of `O` has
frame-path class equal to the orbit frame class of `O`.  This is the exact
statement needed to discharge the `after_class`/`before_class` fields of
`SaddleFrameBandSpliceData` from a fiber-level cut decomposition of the
actual orbits (for instance one produced by the committed cyclic-marking
machinery). -/
theorem SimpleClosedOrbitParam.pathLoopClassZ2_framePath_decomposition
    {X : FramedLevelSet n} {V : TamedField X}
    (P : SimpleClosedOrbitParam X V) (O : V.OrbitIndex)
    (hO : V.orbitPoint O ∈ V.orbit P.p)
    {z : ↥X.fiber} (c : Path (⟨P.p, P.hp⟩ : ↥X.fiber) z)
    {δ : Path z z}
    (hδ : δ.Homotopic ((c.symm.trans P.fiberCurve).trans c)) :
    pathLoopClassZ2 (X.framePath δ) = V.orbitFrameClass O := by
  rw [pathLoopClassZ2_congr (X.framePath_homotopic hδ)]
  rw [X.framePath_trans, X.framePath_trans, ← X.framePath_symm]
  have hconj := pathLoopClassZ2_conj (X.framePath c).symm
    (X.framePath P.fiberCurve)
  rw [Path.symm_symm] at hconj
  rw [hconj]
  exact P.pathLoopClassZ2_framePath_of_orbit O hO

/-- Intrinsic form: the frame path of the canonical once-around
parametrization computes the orbit frame class. -/
theorem TamedField.pathLoopClassZ2_framePath_intrinsic
    {X : FramedLevelSet n} (V : TamedField X) (O : V.OrbitIndex) :
    pathLoopClassZ2
        (X.framePath (V.intrinsicSimpleClosedOrbitParam O).fiberCurve) =
      V.orbitFrameClass O :=
  (V.intrinsicSimpleClosedOrbitParam O).pathLoopClassZ2_framePath_of_orbit
    O (V.mem_orbit_self _)

/-! ## The calibrated per-event residual -/

/-- **The saddle frame band-splice data.**  The complete geometric record
behind the actual three-orbit frame splice through one saddle event:

* the after-orbit frame loop decomposes into two exterior frame arcs and
  two band frame arcs;
* each before-orbit frame loop decomposes into an exterior frame arc and a
  local frame arc;
* each after exterior arc is the connector conjugate of the corresponding
  before exterior arc — the frame transport of the exterior flow across
  the critical slab, the connectors being frame paths along the flow lines
  of the marked ends;
* `band_class` is the single genuinely local input: the frame loop around
  the boundary of the saddle band — reversed before-local arc, connector,
  after band arc, connector, reversed before-local arc, connector, after
  band arc, connector — encircles the saddle point exactly once, so its
  stable class is `1`.  This is the `SO(2)` half-twist computation of
  Pontryagin's Theorem 20, isolated from all global data. -/
structure SaddleFrameBandSpliceData
    {Xbefore Xafter : FramedLevelSet n}
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex) where
  afterMark₀ : SOGroup (n + 1)
  afterMark₁ : SOGroup (n + 1)
  afterMark₂ : SOGroup (n + 1)
  afterMark₃ : SOGroup (n + 1)
  beforeMark₀ : SOGroup (n + 1)
  beforeMark₁ : SOGroup (n + 1)
  beforeMark₂ : SOGroup (n + 1)
  beforeMark₃ : SOGroup (n + 1)
  afterExterior₁ : Path afterMark₀ afterMark₁
  afterBand₁ : Path afterMark₁ afterMark₂
  afterExterior₂ : Path afterMark₂ afterMark₃
  afterBand₂ : Path afterMark₃ afterMark₀
  beforeExterior₁ : Path beforeMark₀ beforeMark₁
  beforeLocal₁ : Path beforeMark₁ beforeMark₀
  beforeExterior₂ : Path beforeMark₂ beforeMark₃
  beforeLocal₂ : Path beforeMark₃ beforeMark₂
  connector₀ : Path beforeMark₀ afterMark₀
  connector₁ : Path beforeMark₁ afterMark₁
  connector₂ : Path beforeMark₂ afterMark₂
  connector₃ : Path beforeMark₃ afterMark₃
  after_class :
    Vafter.orbitFrameClass Ohat =
      pathLoopClassZ2
        ((afterExterior₁.trans afterBand₁).trans
          (afterExterior₂.trans afterBand₂))
  before₁_class :
    Vbefore.orbitFrameClass O₁ =
      pathLoopClassZ2 (beforeExterior₁.trans beforeLocal₁)
  before₂_class :
    Vbefore.orbitFrameClass O₂ =
      pathLoopClassZ2 (beforeExterior₂.trans beforeLocal₂)
  exterior₁_transport :
    afterExterior₁.Homotopic
      ((connector₀.symm.trans beforeExterior₁).trans connector₁)
  exterior₂_transport :
    afterExterior₂.Homotopic
      ((connector₂.symm.trans beforeExterior₂).trans connector₃)
  band_class :
    pathLoopClassZ2
      (((beforeLocal₁.symm.trans connector₁).trans
          (afterBand₁.trans connector₂.symm)).trans
        ((beforeLocal₂.symm.trans connector₃).trans
          (afterBand₂.trans connector₀.symm))) = 1

namespace SaddleFrameBandSpliceData

variable {Xbefore Xafter : FramedLevelSet n}
variable {Vbefore : TamedField Xbefore} {Vafter : TamedField Xafter}
variable {O₁ O₂ : Vbefore.OrbitIndex} {Ohat : Vafter.OrbitIndex}

/-- **The actual frame splice from band data.**  The exterior frame
contributions cancel between the before and after decompositions; the band
comparison loop contributes the half-twist `1`. -/
theorem frame_splice
    (F : SaddleFrameBandSpliceData Vbefore Vafter O₁ O₂ Ohat) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  have hA₁ : Path.Homotopic.Quotient.mk F.afterExterior₁ =
      ((Path.Homotopic.Quotient.mk F.connector₀).symm.trans
        (Path.Homotopic.Quotient.mk F.beforeExterior₁)).trans
        (Path.Homotopic.Quotient.mk F.connector₁) := by
    rw [← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr F.exterior₁_transport
  have hA₂ : Path.Homotopic.Quotient.mk F.afterExterior₂ =
      ((Path.Homotopic.Quotient.mk F.connector₂).symm.trans
        (Path.Homotopic.Quotient.mk F.beforeExterior₂)).trans
        (Path.Homotopic.Quotient.mk F.connector₃) := by
    rw [← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.eq.mpr F.exterior₂_transport
  have hmain := quotLoopClassZ2_band_splice
    (Path.Homotopic.Quotient.mk F.afterExterior₁)
    (Path.Homotopic.Quotient.mk F.afterBand₁)
    (Path.Homotopic.Quotient.mk F.afterExterior₂)
    (Path.Homotopic.Quotient.mk F.afterBand₂)
    (Path.Homotopic.Quotient.mk F.beforeExterior₁)
    (Path.Homotopic.Quotient.mk F.beforeLocal₁)
    (Path.Homotopic.Quotient.mk F.beforeExterior₂)
    (Path.Homotopic.Quotient.mk F.beforeLocal₂)
    (Path.Homotopic.Quotient.mk F.connector₀)
    (Path.Homotopic.Quotient.mk F.connector₁)
    (Path.Homotopic.Quotient.mk F.connector₂)
    (Path.Homotopic.Quotient.mk F.connector₃)
    hA₁ hA₂
  simp only [← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, quotLoopClassZ2_mk] at hmain
  rw [F.after_class, F.before₁_class, F.before₂_class, hmain, F.band_class]

/-- **Exact calibration.**  Conversely, the committed splice equation
already realizes band data, so the residual introduced here is precisely
as strong as the committed one: no strength is lost by attacking the band
picture instead of the raw equation. -/
def ofFrameSplice
    (hsplice : Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1) :
    SaddleFrameBandSpliceData Vbefore Vafter O₁ O₂ Ohat := by
  refine
    { afterMark₀ := 1
      afterMark₁ := 1
      afterMark₂ := 1
      afterMark₃ := 1
      beforeMark₀ := 1
      beforeMark₁ := 1
      beforeMark₂ := 1
      beforeMark₃ := 1
      afterExterior₁ := Path.refl 1
      afterBand₁ := freeToBased (Vafter.orbitFrameLoop Ohat)
        (Vafter.orbitFrameLoop_closed Ohat)
      afterExterior₂ := Path.refl 1
      afterBand₂ := Path.refl 1
      beforeExterior₁ := Path.refl 1
      beforeLocal₁ := freeToBased (Vbefore.orbitFrameLoop O₁)
        (Vbefore.orbitFrameLoop_closed O₁)
      beforeExterior₂ := Path.refl 1
      beforeLocal₂ := freeToBased (Vbefore.orbitFrameLoop O₂)
        (Vbefore.orbitFrameLoop_closed O₂)
      connector₀ := Path.refl 1
      connector₁ := Path.refl 1
      connector₂ := Path.refl 1
      connector₃ := Path.refl 1
      after_class := ?_
      before₁_class := ?_
      before₂_class := ?_
      exterior₁_transport := ?_
      exterior₂_transport := ?_
      band_class := ?_ }
  · rw [pathLoopClassZ2_trans, pathLoopClassZ2_trans, pathLoopClassZ2_trans,
      pathLoopClassZ2_freeToBased]
    simp only [pathLoopClassZ2_refl]
    show Vafter.orbitFrameClass Ohat = 0 + Vafter.orbitFrameClass Ohat + (0 + 0)
    ring
  · rw [pathLoopClassZ2_trans, pathLoopClassZ2_freeToBased]
    simp only [pathLoopClassZ2_refl]
    show Vbefore.orbitFrameClass O₁ = 0 + Vbefore.orbitFrameClass O₁
    ring
  · rw [pathLoopClassZ2_trans, pathLoopClassZ2_freeToBased]
    simp only [pathLoopClassZ2_refl]
    show Vbefore.orbitFrameClass O₂ = 0 + Vbefore.orbitFrameClass O₂
    ring
  · simp only [Path.refl_symm]
    exact ((Path.Homotopic.trans_refl _).trans
      (Path.Homotopic.trans_refl _)).symm
  · simp only [Path.refl_symm]
    exact ((Path.Homotopic.trans_refl _).trans
      (Path.Homotopic.trans_refl _)).symm
  · simp only [Path.refl_symm]
    rw [pathLoopClassZ2_trans, pathLoopClassZ2_trans, pathLoopClassZ2_trans,
      pathLoopClassZ2_trans, pathLoopClassZ2_trans, pathLoopClassZ2_trans,
      pathLoopClassZ2_trans]
    simp only [pathLoopClassZ2_refl, pathLoopClassZ2_symm,
      pathLoopClassZ2_freeToBased]
    show (Vbefore.orbitFrameClass O₁ + 0) +
        (Vafter.orbitFrameClass Ohat + 0) +
      ((Vbefore.orbitFrameClass O₂ + 0) + (0 + 0)) = 1
    rw [hsplice]
    have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
    calc
      Vbefore.orbitFrameClass O₁ + 0 +
          (Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 + 0) +
          (Vbefore.orbitFrameClass O₂ + 0 + (0 + 0)) =
          (Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₁) +
            (Vbefore.orbitFrameClass O₂ + Vbefore.orbitFrameClass O₂) + 1 := by
        ring
      _ = 0 + 0 + 1 := by rw [htwo, htwo]
      _ = 1 := by ring

end SaddleFrameBandSpliceData

/-! ## The chronological specializations -/

variable {X₀ X₁ : FramedLevelSet n}
variable {S₀ : FiberSign X₀} {S₁ : FiberSign X₁}
variable {SC : SignedFramedLevelCobordism S₀ S₁}

namespace ValueSeparatedSignedMorsePackage

/-- Band-splice data on the three actual chronological merge orbits. -/
abbrev ChronologicalSaddleMergeFrameBandData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleFrameBandSpliceData
    (D.chronologicalBeforeField t ht)
    (D.chronologicalAfterField t ht)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .positive)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)

/-- Band-splice data on the three actual chronological split orbits, read
from the two-component positive side. -/
abbrev ChronologicalSaddleSplitFrameBandData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle) :=
  SaddleFrameBandSpliceData
    (D.chronologicalAfterField t ht)
    (D.chronologicalBeforeField t ht)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .negative)
    (D.chronologicalSaddlePositiveOrbit t ht hindex .positive)
    (D.chronologicalSaddleNegativeOrbit t ht hindex .negative)

/-- The single residual merge supply equation, from merge band data. -/
theorem chronologicalSaddleMergeActualFrameClassSupply_of_bandData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleMergeFrameBandData t ht hindex) :
    D.ChronologicalSaddleMergeActualFrameClassSupply t ht hindex :=
  ⟨F.frame_splice⟩

/-- The single residual split supply equation, from split band data. -/
theorem chronologicalSaddleSplitActualFrameClassSupply_of_bandData
    (D : ValueSeparatedSignedMorsePackage SC)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (hindex : (D.position.eventModel t ht).index = .saddle)
    (F : D.ChronologicalSaddleSplitFrameBandData t ht hindex) :
    D.ChronologicalSaddleSplitActualFrameClassSupply t ht hindex :=
  ⟨F.frame_splice⟩

end ValueSeparatedSignedMorsePackage

/-! ## The family-level residual and the reduction endpoint -/

/-- **The reduced residual of the saddle frontier.**  Per chronological
saddle event and conditionally on the (pairing-derived) topology side, one
band-splice record on the three actual chronological orbits.  By
`SaddleFrameBandSpliceData.ofFrameSplice` this is *exactly* as strong as
the committed residual `ProductionMorseSaddleTopologyFrameSupplies`; its
value is that the genuinely geometric content is separated into the three
independently attackable fields — decomposition, exterior transport, and
the local band class `1`. -/
abbrev ProductionMorseSaddleFrameBandInputs (a : ℕ) :=
  ∀ {X Y : FramedLevelSet (a + 2)}
    {S : FiberSign X} {T : FiberSign Y}
    (C : SignedFramedLevelCobordism S T)
    (D : ValueSeparatedSignedMorsePackage C)
    (t : ℝ) (ht : t ∈ D.position.eventTimes)
    (_hpositive : D.position.eventCenter t ht ∈
      (D.signedOutput.labelMorsePosition D.position).positiveCenters)
    (hindex : (D.position.eventModel t ht).index = .saddle),
      (D.ChronologicalSaddleMergeTopology t ht hindex →
        Nonempty (D.ChronologicalSaddleMergeFrameBandData t ht hindex)) ∧
      (D.ChronologicalSaddleSplitTopology t ht hindex →
        Nonempty (D.ChronologicalSaddleSplitFrameBandData t ht hindex))

/-- **Reduction endpoint.**  A family of topology-conditional band-splice
records resolves the committed frame-supply residual. -/
theorem productionMorseSaddleTopologyFrameSupplies_of_frameBandInputs
    {a : ℕ} (K : ProductionMorseSaddleFrameBandInputs a) :
    ProductionMorseSaddleTopologyFrameSupplies a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmerge, hsplit⟩ := K C D t ht hpositive hindex
  constructor
  · intro Htop
    obtain ⟨F⟩ := hmerge Htop
    exact D.chronologicalSaddleMergeActualFrameClassSupply_of_bandData
      t ht hindex F
  · intro Htop
    obtain ⟨F⟩ := hsplit Htop
    exact D.chronologicalSaddleSplitActualFrameClassSupply_of_bandData
      t ht hindex F

/-- The two family residuals are equivalent: the reduction loses nothing. -/
theorem productionMorseSaddleFrameBandInputs_of_topologyFrameSupplies
    {a : ℕ} (K : ProductionMorseSaddleTopologyFrameSupplies a) :
    ProductionMorseSaddleFrameBandInputs a := by
  intro X Y S T C D t ht hpositive hindex
  obtain ⟨hmerge, hsplit⟩ := K C D t ht hpositive hindex
  constructor
  · intro Htop
    exact ⟨SaddleFrameBandSpliceData.ofFrameSplice
      (hmerge Htop).frame_splice⟩
  · intro Htop
    exact ⟨SaddleFrameBandSpliceData.ofFrameSplice
      (hsplit Htop).frame_splice⟩

/-- Capstone wiring: band inputs plus a pairing family feed the complete
family of saddle exterior geometries. -/
theorem productionMorseSaddleExteriorGeometries_of_frameBandInputs
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleFrameBandInputs a) :
    ProductionMorseSaddleExteriorGeometries a :=
  productionMorseSaddleExteriorGeometries_of_pairingFamily KA
    (productionMorseSaddleTopologyFrameSupplies_of_frameBandInputs K)

/-- Capstone wiring: band inputs plus a pairing family feed the final
production saddle frontier. -/
theorem productionMorseSaddleSupplies_of_frameBandInputs
    {a : ℕ} (KA : ProductionMorseSaddlePairingFamily a)
    (K : ProductionMorseSaddleFrameBandInputs a) :
    ProductionMorseSaddleSupplies a :=
  productionMorseSaddleSupplies_of_pairingFamily KA
    (productionMorseSaddleTopologyFrameSupplies_of_frameBandInputs K)

end Submission
