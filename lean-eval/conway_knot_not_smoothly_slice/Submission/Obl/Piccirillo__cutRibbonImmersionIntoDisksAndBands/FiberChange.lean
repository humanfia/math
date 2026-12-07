import Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands.Region

namespace Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands

open Function Filter Set Topology Metric
open Submission.Lib.RibbonSurface
open scoped ContDiff Manifold

noncomputable section

structure FiberChange (c : ℝ) where
  y : Plane → ℝ
  smooth : ContDiff ℝ ∞ y
  center : ∀ v, y (c,v) = v
  support : Set ℝ
  compact : IsCompact support
  outside : ∀ x v, v ∉ support → y (x,v) = v
  diffeo : ∀ᶠ x in 𝓝 c, ∃ e : ℝ ≃ₘ[ℝ] ℝ, ∀ v, e v = y (x,v)

def FiberChange.plane {c} (D : FiberChange c) (p : Plane) : Plane := (p.1,D.y p)

theorem FiberChange.smooth_plane {c} (D : FiberChange c) : ContDiff ℝ ∞ D.plane :=
  contDiff_fst.prodMk D.smooth

theorem FiberChange.regular {c} (D : FiberChange c) :
    ∀ᶠ x in 𝓝 c, ∀ v : ℝ, Injective (fderiv ℝ D.plane (x,v)) := by
  filter_upwards [D.diffeo] with x ⟨e,he⟩ v
  let d := fderiv ℝ D.y (x,v)
  have der := (D.smooth.differentiable (by decide) (x,v)).hasFDerivAt
  have dh := der.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))
  have ne : d (0,1) ≠ 0 := by
    have eq : e.symm ∘ D.y ∘ Prod.mk x = id := by funext y; change e.symm (D.y (x,y)) = y; simp [← he]
    have k := ((e.symm.contMDiff.contDiff.differentiable (by decide) _).hasDerivAt.comp v dh).deriv
    intro hz
    rw [eq,deriv_id] at k
    change (1 : ℝ) = _ * d (0,1) at k
    simp [hz] at k
  have pd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (x,v))).prodMk der
  apply (injective_iff_map_eq_zero _).mpr
  intro w hw
  change fderiv ℝ (fun p : Plane => (p.1,D.y p)) (x,v) w = 0 at hw
  rw [pd.fderiv] at hw
  obtain ⟨ex,ey⟩ := Prod.mk.inj hw
  have wx : w.1 = 0 := ex
  have vy : w = w.2 • ((0,1) : Plane) := by ext <;> simp [wx]
  change d w = 0 at ey
  rw [vy,map_smul,smul_eq_mul] at ey
  exact Prod.ext wx ((mul_eq_zero.mp ey).resolve_right ne)

def FiberChange.agrees {c} (D : FiberChange c) (K R : Set Plane) (p : Plane) : Prop :=
  (D.plane p ∈ K ↔ p.2 ∈ fiber K c) ∧ (D.plane p ∈ R ↔ p.2 ∈ fiber R c)

/-- Straighten all the regular crossings of one vertical line, keeping its
fold (if present) fixed on a neighborhood. -/
theorem normalize_fiber {K R : Set Plane} (P : SweepRegion K R) (c : ℝ) :
    ∃ D : FiberChange c,
      (∀ y, (c,y) ∉ P.turns → ∀ᶠ p in 𝓝 (c,y), D.agrees K R p) ∧
      ∀ y, (c,y) ∈ P.turns → D.plane =ᶠ[𝓝 (c,y)] id := by
  classical
  let C := fiber R c
  let A := {v ∈ C | (c,v) ∉ P.turns}
  have fin := P.finite_fiber c
  have fa : A.Finite := fin.subset (fun _ h => h.1)
  let : Fintype A := fa.fintype
  let G (i : A) := (P.regular (c,i.val) i.property.1 i.property.2).some
  have existsB (i : A) : ∃ b : ContDiffBump (i : ℝ), ∀ v ∈ C, v ≠ i.val → v ∉ tsupport (b : ℝ → ℝ) := by
    let O := (C \ {i.val})ᶜ
    have op : O ∈ 𝓝 (i : ℝ) := (fin.sdiff (t := {i.val})).isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨a,ha,sub⟩ := nhds_basis_closedBall.mem_iff.mp op
    let b : ContDiffBump (i : ℝ) := ⟨a/2,a,half_pos ha,half_lt_self ha⟩
    refine ⟨b,fun v hv ne hv' => ?_⟩
    rw [b.tsupport_eq] at hv'
    exact sub hv' ⟨hv,ne⟩
  choose b hb using existsB
  let F (p : Plane) := p.2 + ∑ i : A, b i p.2 * ((G i).graph p.1 - i.val)
  have sf : ContDiff ℝ ∞ F := contDiff_snd.add (ContDiff.sum (fun i _ =>
    ((b i).contDiff.comp contDiff_snd).mul (((G i).smooth.comp contDiff_fst).sub contDiff_const)))
  have fc (y : ℝ) : F (c,y) = y := by
    simp only [F,show ∀ i : A, (G i).graph c = i.val from fun i => (G i).value,sub_self,mul_zero,Finset.sum_const_zero,add_zero]
  let T := ⋃ i : A, tsupport (b i : ℝ → ℝ)
  have ct : IsCompact T := isCompact_iUnion fun i => (b i).hasCompactSupport
  have fo (x v : ℝ) (hx : v ∉ T) : F (x,v) = v := by
    have z (i : A) : b i v = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hx (mem_iUnion_of_mem i h))
    simp [F,z]
  let D : FiberChange c := ⟨F,sf,fc,T,ct,fo,Lib.MarkedSuperlevels.eventually_diffeomorph sf fc ct fo⟩
  have germ (v : ℝ) (hv : v ∈ C) : ∀ᶠ y in 𝓝 v, ∀ i : A, b i y = if v = i.val then 1 else 0 := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases h : v = i.val
    · subst v
      simpa [Filter.EventuallyEq] using (b i).eventuallyEq_one
    · simpa [h,Filter.EventuallyEq] using notMem_tsupport_iff_eventuallyEq.mp (hb i v hv h)
  have center (y : ℝ) : D.plane (c,y) = (c,y) := Prod.ext rfl (fc y)
  have atc (y : ℝ) : Tendsto D.plane (𝓝 (c,y)) (𝓝 (c,y)) := by
    have h : Tendsto D.plane (𝓝 (c,y)) (𝓝 (D.plane (c,y))) := D.smooth_plane.continuous.continuousAt
    rwa [center] at h
  refine ⟨D,fun y noturn => ?_,fun y turn => ?_⟩
  · by_cases hy : y ∈ C
    · let k : A := ⟨y,hy,noturn⟩
      have bk : ∀ᶠ w in 𝓝 (c,y), D.y w = w.2 + ((G k).graph w.1 - y) := by
        filter_upwards [(continuous_snd.continuousAt (x := (c,y))).eventually (germ y hy)] with w hw
        change _ + ∑ i : A, _ = _
        congr 1
        rw [Finset.sum_eq_single k]
        · rw [hw,ite_eq_left (show y = k.val from rfl),one_mul]
        · intro i _ ne
          rw [hw,ite_eq_right (fun e => ne (Subtype.ext e.symm)),zero_mul]
        · simp
      filter_upwards [bk,(atc y).eventually (G k).germ,
        (continuous_snd.continuousAt (x := (c,y))).eventually (G k).section_germ] with w hw h g
      have vsub : D.plane w ∈ K ↔ side (G k).up ((G k).graph w.1) (D.y w) := h.1
      have er : D.plane w ∈ R ↔ D.y w = (G k).graph w.1 := h.2
      refine ⟨vsub.trans (Iff.trans ?_ g.1.symm),er.trans (Iff.trans ?_ g.2.symm)⟩
      · rw [hw]
        change side (G k).up _ _ ↔ side (G k).up y w.2
        cases (G k).up <;> dsimp [side] <;> constructor <;> intro q <;> linarith
      · rw [hw]; change _ ↔ w.2 = y; constructor <;> intro q <;> linarith
    · have nh := P.off_rim (p := (c,y)) hy
      have tz : Tendsto (fun w : Plane => (c,w.2)) (𝓝 (c,y)) (𝓝 (c,y)) :=
        (continuous_const.prodMk continuous_snd).continuousAt
      filter_upwards [(atc y).eventually nh,tz.eventually nh] with w h h'
      exact ⟨h.1.trans h'.1.symm,iff_of_false h.2 h'.2⟩
  · have hr : y ∈ C := P.onR turn
    filter_upwards [(continuous_snd.continuousAt (x := (c,y))).eventually (germ y hr)] with w hw
    have z (i : A) : b i w.2 = 0 := by
      have ne : y ≠ i.val := fun he => i.property.2 (he ▸ turn)
      rw [hw,ite_eq_right ne]
    exact Prod.ext rfl (by change F w = w.2; simp [F,z])

theorem FiberChange.uniform {K R : Set Plane} {c : ℝ} (D : FiberChange c) (P : SweepRegion K R)
    {A : Set ℝ} (closed : IsClosed A)
    (local_agree : ∀ y ∈ A, ∀ᶠ p in 𝓝 (c,y), D.agrees K R p) :
    ∀ᶠ x in 𝓝 c, ∀ y ∈ A, D.agrees K R (x,y) := by
  let T := D.support ∪ Prod.snd '' K
  have cmp : IsCompact T := D.compact.union (P.compact.image continuous_snd)
  have all : ∀ᶠ x in 𝓝 c, ∀ y ∈ T ∩ A, D.agrees K R (x,y) :=
    (cmp.inter_right closed).eventually_forall_of_forall_eventually (fun y hy => local_agree y hy.2)
  have rk : R ⊆ K := P.boundary ▸ P.compact.isClosed.frontier_subset
  filter_upwards [all] with x hx y hy
  by_cases h : y ∈ T
  · exact hx y ⟨h,hy⟩
  · have out (v : ℝ) : (v,y) ∉ K := fun hv => h (Or.inr (mem_image_of_mem Prod.snd hv))
    have eq : D.plane (x,y) = (x,y) := Prod.ext rfl (D.outside x y (fun w => h (Or.inl w)))
    change (_ ∈ K ↔ (c,y) ∈ K) ∧ (_ ∈ R ↔ (c,y) ∈ R)
    rw [eq]
    exact ⟨iff_of_false (out _) (out _),iff_of_false (fun u => out _ (rk u)) (fun u => out _ (rk u))⟩

end
end Submission.Obl.Piccirillo__cutRibbonImmersionIntoDisksAndBands
