-- Adapted from: here:o031
import Submission.Lib.DiskMeridians

/-! Configurations obtained by intersecting a family of positively transverse
closed curves with the pages of a circle fibration. -/

namespace Submission.Lib.TransverseLinkPages

open Function Set Filter Topology TopologicalSpace
open Submission.Lib.DiskMeridians
open scoped unitInterval

variable {B : Type*} [TopologicalSpace B] {π : ℝ → B}

/-- A positively transverse circle has an increasing angular lift on its
unwrapped source circle. No initial angle is prescribed. -/
def Positive (π : ℝ → B) (g : ℝ → B) : Prop :=
  ∃ e : ℝ ≃o ℝ, ∀ x, π (e x) = g x

/-- A covering of the angular coordinate with deck translations given by
the integers, in units of one turn. -/
structure AngularCover (π : ℝ → B) : Prop where
  covering : IsCoveringMap π
  fibers : ∀ {s t}, π s = π t ↔ ∃ k : ℤ, s = t+k

private theorem AngularCover.lifts_differ (cover : AngularCover π)
    {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] (a b : C(X,ℝ))
    (h : ∀ x, π (a x) = π (b x)) (x₀ : X) : ∃ k : ℤ, ∀ x, a x = b x+k := by
  obtain ⟨k,hk⟩ := cover.fibers.mp (h x₀)
  have eq : π ∘ a = π ∘ (fun x => b x+k) :=
    funext fun x => (h x).trans (cover.fibers.mpr ⟨k,rfl⟩).symm
  exact ⟨k,congrFun (cover.covering.eq_of_comp_eq a.continuous (b.continuous.add continuous_const) eq x₀ hk)⟩

/-- Lift an entire family from its angular coordinates. The integer drift is
the same throughout the family, even though the hypothesis gives increasing
lifts independently at each time. -/
theorem clocks (cover : AngularCover π) (g : C(I × ℝ,B))
    (period : ∀ s, Periodic (fun x => g (s,x)) 1)
    (pos : ∀ s, Positive π (fun x => g (s,x))) :
    ∃ (d : ℕ+) (e : I → ℝ ≃o ℝ), Continuous (fun p : I × ℝ => e p.1 p.2) ∧
      (∀ s x, π (e s x) = g (s,x)) ∧
      ∀ s x, e s (x+1) = e s x + d.val := by
  obtain ⟨e₀,he₀⟩ := pos 0
  let f : C(I × ℝ,ℝ) := cover.covering.liftHomotopy g ⟨e₀,e₀.continuous⟩ (fun x => (he₀ x).symm)
  have lifts (s : I) (x : ℝ) : π (f (s,x)) = g (s,x) :=
    congrFun (cover.covering.liftHomotopy_lifts g ⟨e₀,e₀.continuous⟩ _) (s,x)
  have iso (s : I) : ∃ e : ℝ ≃o ℝ, ∀ x, e x = f (s,x) := by
    obtain ⟨e,he⟩ := pos s
    let u : C(ℝ,ℝ) := ⟨fun x => f (s,x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
    obtain ⟨k,hk⟩ := cover.lifts_differ u ⟨e,e.continuous⟩ (fun x => (lifts s x).trans (he x).symm) 0
    exact ⟨e.trans (OrderIso.addRight (k:ℝ)),fun x => (hk x).symm⟩
  choose e he using iso
  let f' : C(I × ℝ,ℝ) := ⟨fun p => f (p.1,p.2+1),
    f.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))⟩
  obtain ⟨k,hk⟩ := cover.lifts_differ f' f
    (fun p => (lifts _ _).trans ((period _ _).trans (lifts _ _).symm)) (0,0)
  have shift (s : I) (x : ℝ) : e s (x+1) = e s x + k := by
    rw [he,he]
    exact hk (s,x)
  have kp : 0 < (k:ℝ) := by
    have inc := (e 0).strictMono (show (0:ℝ) < 0+1 by norm_num)
    rw [shift] at inc
    linarith
  have kp' : (0:ℤ) < k := by exact_mod_cast kp
  refine ⟨⟨k.toNat,by omega⟩,e,?_,fun s x => (he s x) ▸ lifts s x,?_⟩
  · simpa only [he] using f.continuous
  · intro s x
    have h : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kp'.le
    change e s (x+1) = e s x + (k.toNat:ℝ)
    rw [h,shift]

/-- Inverting a jointly continuous family of increasing real homeomorphisms
is continuous in both the family parameter and the prescribed value. -/
theorem continuous_inverse {X : Type*} [TopologicalSpace X] (e : X → ℝ ≃o ℝ)
    (he : Continuous (fun p : X × ℝ => e p.1 p.2)) :
    Continuous (fun p : X × ℝ => (e p.1).symm p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have fixed (x : ℝ) : Continuous (fun q : X × ℝ => e q.1 x) :=
    he.comp (continuous_fst.prodMk continuous_const)
  apply tendsto_order.2
  constructor
  · intro b hb
    have h : e p.1 b < p.2 := (e p.1).lt_symm_apply.mp hb
    exact Filter.Eventually.mono ((isOpen_lt (fixed b) continuous_snd).mem_nhds h) fun q hq =>
      (e q.1).lt_symm_apply.mpr hq
  · intro b hb
    have h : p.2 < e p.1 b := (e p.1).symm_apply_lt.mp hb
    exact Filter.Eventually.mono ((isOpen_lt continuous_snd (fixed b)).mem_nhds h) fun q hq =>
      (e q.1).symm_apply_lt.mpr hq

private theorem drift_int {e : ℝ → ℝ} {d : ℝ} (h : ∀ x, e (x+1) = e x+d) (j : ℤ) (x : ℝ) :
    e (x+j) = e x + j*d := by
  have p : Periodic (fun u => e u - u*d) 1 := fun u => by
    change e (u+1) - (u+1)*d = e u - u*d
    rw [h]
    ring
  have eq := p.int_mul j x
  simp only [mul_one] at eq
  linarith only [show e (x+j) - (x+j)*d = e x - x*d from eq]


/-- A motion of disjoint oriented circles in the complement of the braid
axis, in angle and page coordinates, parametrized periodically on each source
circle. Positive angular traversal is a condition on individual time slices. -/
structure Motion (π : ℝ → B) (ι : Type*) where
  curve : ι → C(I × ℝ,B × ℂ)
  period : ∀ i s, Periodic (fun u => curve i (s,u)) 1
  embedded : ∀ s i j u v, curve i (s,u) = curve j (s,v) → i = j ∧ ∃ k : ℤ, u = v+k
  positive : ∀ i s, Positive π (fun u => (curve i (s,u)).1)

def sectionAt {ι : Type*} (M : Motion π ι) (s : I) (angle : B) : Set ℂ :=
  {z | ∃ i u, M.curve i (s,u) = (angle,z)}

private theorem index_unique {d : ℕ+} {i j : Fin d.val} {k : ℤ}
    (h : (i.val:ℝ) = j.val + k*d.val) : i = j := by
  have h' : (i.val:ℤ) = j.val + k*d.val := by exact_mod_cast h
  have hm := congrArg (fun x : ℤ => x % d.val) h'
  change (i.val:ℤ) % d.val = (j.val + k*(d.val:ℤ)) % d.val at hm
  simp only [Int.add_mul_emod_self_right] at hm
  have hi : (i.val:ℤ) < d.val := by exact_mod_cast i.isLt
  have hj : (j.val:ℤ) < d.val := by exact_mod_cast j.isLt
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) hi,Int.emod_eq_of_lt (Int.natCast_nonneg _) hj] at hm
  exact Fin.ext (by exact_mod_cast hm)

/-- Intersect the actual moving circles with every page. Each positive
component of angular degree d contributes exactly d continuous sections on
the cut angular line. Unwrapping the angle once can permute those sections. -/
theorem configurations (cover : AngularCover π) {ι : Type*} [Fintype ι] (M : Motion π ι) :
    ∃ (n : ℕ) (F : C(I × ℝ,Conf n)), ∀ s t,
      ((F (s,t)).val : Set ℂ) = sectionAt M s (π t) := by
  classical
  have clocks (i : ι) := clocks cover
    (⟨fun p => (M.curve i p).1, (M.curve i).continuous.fst⟩ : C(I × ℝ,B))
    (fun s u => congrArg Prod.fst (M.period i s u)) (M.positive i)
  choose d a cont phase drift using clocks
  let J := (i : ι) × Fin (d i).val
  let T (w : I × ℝ) (j : J) : ℝ := (a j.1 w.1).symm (w.2+j.2.val)
  let sheet (w : I × ℝ) (j : J) : ℂ := (M.curve j.1 (w.1,T w j)).2
  have cT (j : J) : Continuous (fun w => T w j) :=
    (continuous_inverse (a j.1) (cont j.1)).comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const))
  have csheet (j : J) : Continuous (fun w => sheet w j) :=
    (M.curve j.1).continuous.snd.comp (continuous_fst.prodMk (cT j))
  have land (w : I × ℝ) (j : J) :
      M.curve j.1 (w.1,T w j) = (π w.2,sheet w j) := by
    refine Prod.ext ?_ rfl
    change (M.curve j.1 (w.1,T w j)).1 = π w.2
    have h := phase j.1 w.1 (T w j)
    change π (a j.1 w.1 (T w j)) = (M.curve j.1 (w.1,T w j)).1 at h
    rw [← h]
    simp only [T,OrderIso.apply_symm_apply]
    exact cover.fibers.mpr ⟨j.2.val,by simp⟩
  have distinct (w : I × ℝ) : Injective (sheet w) := by
    rintro ⟨i,l⟩ ⟨j,r⟩ h
    obtain ⟨ei,k,ek⟩ := M.embedded w.1 i j _ _
      ((land w ⟨i,l⟩).trans ((congrArg (Prod.mk (π w.2)) h).trans (land w ⟨j,r⟩).symm))
    subst j
    have eq := congrArg (a i w.1) ek
    rw [drift_int (drift i w.1)] at eq
    simp only [T,OrderIso.apply_symm_apply] at eq
    exact congrArg (Sigma.mk i) (index_unique (by linarith only [eq] : (l.val:ℝ) = r.val + k*(d i).val))
  have sets (w : I × ℝ) : range (sheet w) = sectionAt M w.1 (π w.2) := by
    ext z
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨j.1,T w j,land w j⟩
    rintro ⟨i,v,hv⟩
    have θ : π (a i w.1 v) = π w.2 := (phase i w.1 v).trans (congrArg Prod.fst hv)
    obtain ⟨k,hk⟩ := cover.fibers.mp θ
    let m : ℤ := (d i).val
    have hp : 0 < m := Int.natCast_pos.mpr (d i).property
    let r : Fin (d i).val := ⟨(k%m).toNat,by
      have lo := Int.emod_nonneg k hp.ne'
      have hi := Int.emod_lt_of_pos k hp
      change (k%m).toNat < m.toNat
      omega⟩
    let q := k/m
    have castR : (r.val:ℤ) = k%m := Int.toNat_of_nonneg (Int.emod_nonneg k hp.ne')
    have decomp : (k:ℝ) = r.val + q*(d i).val := by
      exact_mod_cast (show k = (r.val:ℤ)+q*m by rw [castR,mul_comm,Int.emod_add_mul_ediv])
    let j : J := ⟨i,r⟩
    have move : v = T w j + q := by
      apply (a i w.1).injective
      rw [drift_int (drift i w.1),hk]
      change w.2 + (k:ℝ) = a i w.1 ((a i w.1).symm (w.2+r.val)) + q*(d i).val
      rw [OrderIso.apply_symm_apply,decomp]
      ring
    have hp' : M.curve i (w.1,v) = M.curve i (w.1,T w j) := by
      rw [move]
      simpa only [mul_one] using (M.period i w.1).int_mul q (T w j)
    exact ⟨j,congrArg Prod.snd (hp'.symm.trans hv)⟩
  let e := (Fintype.equivFin J).symm
  let F (w : I × ℝ) : Conf (Fintype.card J) :=
    ⟨⟨range (sheet w),(finite_range _).isCompact⟩,⟨e.trans (Equiv.ofInjective _ (distinct w))⟩⟩
  have contF : Continuous F := by
    let := TopologicalSpace.vietoris ℂ
    apply (Topology.IsInducing.subtypeVal (t := {K : Compacts ℂ | Nonempty (Fin (Fintype.card J) ≃ (K : Set ℂ))})).continuous_iff.mpr
    apply Compacts.isEmbedding_coe.isInducing.continuous_iff.mpr
    exact TopologicalSpace.vietoris.continuous_range_of_finite.comp (continuous_pi csheet)
  exact ⟨Fintype.card J,⟨F,contF⟩,fun s t => sets (s,t)⟩

end Submission.Lib.TransverseLinkPages
