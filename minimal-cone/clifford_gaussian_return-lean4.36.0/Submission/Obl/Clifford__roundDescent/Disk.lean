import Submission.Obl.Clifford__roundDescent.Annulus
import Submission.Obl.Clifford__roundDescent.Even
import Submission.Obl.Clifford__roundTube.Disk

/-! From rotation words to the disk. -/
noncomputable section
open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordElliptic Submission.Lib.CliffordProfile
open Submission.Lib.CliffordRound Submission.Lib.CliffordSobolev
open scoped Topology ContDiff
namespace Submission.Obl.Clifford__roundDescent

variable {k : ℕ}

theorem split_dot (p : Pt k) :
    dot p p = dot (foot p) (foot p) + dot (axial p) (axial p) := Fintype.sum_sum_type _

theorem foot_mem {p : Pt k} (hp : p ∈ shell k) : foot p ∈ disk := by
  change dot p p = 1 at hp
  rw [split_dot] at hp
  exact le_of_add_le_of_nonneg_left hp.le (dot_nonneg _)

theorem axial_sq {p : Pt k} (hp : p ∈ shell k) :
    dot (axial p) (axial p) = 1 - dot (foot p) (foot p) := by
  change dot p p = 1 at hp
  rw [split_dot] at hp
  linarith

theorem exchange_sq (y : Y) : dot (exchange y) (exchange y) = dot y y := by
  simp [dot,exchange,Fin.sum_univ_succ]
  ring

theorem exchange_mem {y : Y} (hy : y ∈ disk) : exchange y ∈ disk := by
  change dot (exchange y) (exchange y) ≤ 1
  rwa [exchange_sq]

def meridian (j : Fin k) (z : Half.SpaceTime) : Pt k := Sum.elim z.2 (z.1 • axis j)

theorem meridian_sq (j : Fin k) (z : Half.SpaceTime) :
    dot (meridian j z) (meridian j z) = dot z.2 z.2 + z.1 ^ 2 := by
  rw [split_dot]
  change dot z.2 z.2 + dot (z.1 • axis j) (z.1 • axis j) = _
  rw [dot_left,dot_right,dot_of_axis]
  simp [axis,sq]

def liftFoot (j : Fin k) (y : Y) := meridian j (Real.sqrt (1 - dot y y),y)

theorem lift_mem (j : Fin k) {y : Y} (hy : y ∈ disk) : liftFoot j y ∈ shell k := by
  change dot (meridian j _) (meridian j _) = 1
  rw [meridian_sq,Real.sq_sqrt (sub_nonneg.mpr hy)]
  ring

def line (j : Fin k) (z : Half.SpaceTime) : Pt k :=
  Real.sqrt (3/2) • meridian j z

def along (j : Fin k) (u : Fn k) := Angular.extend Angular.cutoff u ∘ line j

theorem line_smooth (j : Fin k) : ContDiff ℝ ∞ (line j) := by
  refine ContDiff.const_smul (f := meridian j) (Real.sqrt (3/2)) ?_
  apply contDiff_pi.mpr
  rintro (i | i)
  · exact (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_snd
  · exact contDiff_fst.mul contDiff_const

theorem along_even (j : Fin k) {u : Fn k} (hu : Signed u) : Half.Even (along j u) := by
  intro y r
  let p := line j (-r,y)
  let q := line j (r,y)
  have he : dot p p = dot q q := by
    simp only [p,q,line,dot_left,dot_right,meridian_sq,neg_sq]
  change Angular.extend Angular.cutoff u p = Angular.extend Angular.cutoff u q
  by_cases hp : 0 < dot p p
  · have h₁ : Angular.proj p ∈ shell k := Angular.proj_mem hp
    have h₂ : Angular.proj q ∈ shell k := Angular.proj_mem (he ▸ hp : 0 < dot q q)
    have hf : foot (Angular.proj p) = foot (Angular.proj q) := by
      unfold Angular.proj
      rw [he]
      rfl
    have ha : dot (axial (Angular.proj p)) (axial (Angular.proj p)) =
        dot (axial (Angular.proj q)) (axial (Angular.proj q)) := by
      rw [axial_sq h₁,axial_sq h₂,hf]
    have hb := hu.1 _ h₁ _ h₂ (by rw [hf]; exact ⟨rfl,rfl,rfl⟩) ha
    simp only [Angular.extend,Angular.cutoff,he,hb]
  · have h₁ := (dot_eq_zero p).mp (le_antisymm (not_lt.mp hp) (dot_nonneg _))
    have h₂ := (dot_eq_zero q).mp (he.symm.trans ((dot_eq_zero p).mpr h₁))
    rw [h₁,h₂]

theorem along_trace (j : Fin k) {u : Fn k} (hu : Signed u) {p : Pt k} (hp : p ∈ shell k) :
    along j u (Real.sqrt (1 - dot (foot p) (foot p)),foot p) = u p := by
  have h := lift_mem j (foot_mem hp)
  change Angular.extend Angular.cutoff u (Real.sqrt (3/2) • liftFoot j (foot p)) = _
  rw [Angular.rescale h]
  exact hu.1 _ h _ hp ⟨rfl,rfl,rfl⟩ (by rw [axial_sq h,axial_sq hp]; rfl)

abbrev Ball (k : ℕ) := {u : Fn k // UnitBall u}

structure DiskData (k : ℕ) where
  f : Ball k → Y → ℝ
  sm : ∀ i, ContDiff ℝ ∞ (f i)
  bd : UJ disk 3 f
  trace : ∀ i, ∀ p ∈ shell k, f i (foot p) = i.val p

def graphY (y : Y) : Half.SpaceTime := (1 - dot y y,y)

theorem graphY_smooth : ContDiff ℝ ∞ graphY :=
  (contDiff_const.sub Angular.dotCont).prodMk contDiff_id

theorem graphY_mem : MapsTo graphY disk (Half.posBox disk) := by
  intro y hy
  exact ⟨⟨sub_nonneg.mpr hy,sub_le_self _ (dot_nonneg _)⟩,hy⟩

theorem disk_data (hk : 2 ≤ k) : Nonempty (DiskData k) := by
  let j : Fin k := ⟨0,by omega⟩
  let F := fun i : Ball k => along j i.val
  have h (i : Ball k) : Angular.smooth i.val := i.property.1
  have hs (i) : ContDiff ℝ ∞ (F i) :=
    (Angular.cutoff_weight.extend (h i)).diff.comp (line_smooth j)
  have he (i : Ball k) : Half.Even (F i) := along_even j i.property.2.1
  have hu := annulus (n := 2*3) Angular.cutoff_weight h
    (fun i L hL => i.property.2.2 L (by omega))
  have ht : IsCompact (Half.box disk) := isCompact_Icc.prod Submission.Obl.Clifford__roundTube.disk_geometry.1
  have hb : UJ (Half.box disk) (2*3) F :=
    (UJ.fixed (Ball k) _ ht (fun _ _ => (line_smooth j).contDiffAt)).comp hu
      (fun _ _ _ => mem_univ _)
  obtain ⟨g,hg,heq,hb'⟩ := Half.descend_family (n := 3) Submission.Obl.Clifford__roundTube.disk_geometry.1 hs he hb
  refine ⟨⟨fun i => g i ∘ graphY, fun i => (hg i).comp graphY_smooth,
    (UJ.fixed _ _ Submission.Obl.Clifford__roundTube.disk_geometry.1 (fun _ _ => graphY_smooth.contDiffAt)).comp hb' (fun _ => graphY_mem),
    fun i p hp => ?_⟩⟩
  rw [Function.comp_apply,heq i (show graphY (foot p) ∈ Half.future 0 from
    ⟨(graphY_mem (foot_mem hp)).1.1,mem_univ _⟩)]
  exact along_trace j i.property.2.1 hp

theorem DiskData.blocks (D : DiskData k) (hk : 2 ≤ k) (i : Ball k)
    {y z : Y} (hy : y ∈ disk) (hz : z ∈ disk)
    (hb : sameBlocks (plane y) (plane z)) : D.f i y = D.f i z := by
  let j : Fin k := ⟨0,by omega⟩
  have h₁ := lift_mem j hy
  have h₂ := lift_mem j hz
  have h : dot y y = dot z z := by
    simp [plane,sameBlocks] at hb
    simp [dot,Fin.sum_univ_succ]
    nlinarith [hb.1,hb.2]
  exact (D.trace i _ h₁).trans ((i.property.2.1.1 _ h₁ _ h₂ hb (by
    rw [axial_sq h₁,axial_sq h₂]; exact congrArg (fun a => 1-a) h)).trans
    (D.trace i _ h₂).symm)

theorem DiskData.exch (D : DiskData k) (hk : 2 ≤ k) (i : Ball k)
    {y : Y} (hy : y ∈ disk) : D.f i (exchange y) = - D.f i y := by
  let j : Fin k := ⟨0,by omega⟩
  have h := lift_mem j hy
  have he := lift_mem j (exchange_mem hy)
  have e : liftFoot j (exchange y) = Sum.elim (exchange (foot (liftFoot j y)))
      (axial (liftFoot j y)) := by
    unfold liftFoot
    rw [exchange_sq]
    rfl
  exact (D.trace i _ he).trans (by rw [e,i.property.2.1.2 _ h,← D.trace i _ h]; rfl)

end Submission.Obl.Clifford__roundDescent
