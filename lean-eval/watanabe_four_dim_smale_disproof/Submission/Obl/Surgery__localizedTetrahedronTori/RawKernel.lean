import Submission.Obl.Surgery__localizedTetrahedronTori.ColoredPage
import Submission.Obl.Surgery__localizedTetrahedronTori.RawAssembly
import Mathlib.Geometry.Manifold.Diffeomorph

/-! A local raw pair action obtains its flags in its smooth single-switch
chart. The coordinate permutation fixes the demanded hole collars and has
a smooth completion on every compatible neighboring room. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori.RawAssembly
open PairChoice Set Filter Topology
open scoped ContDiff Manifold
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : Type*}

structure Kernel (T X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] extends LeafRooms X where
  read : Equiv.Perm X
  demand_fixed : ∀ c x, x ∈ demand c → read x = x
  complete : ∀ c, ∃ g : X → X, ContDiff ℝ ∞ g ∧ EqOn read g (enlarged c)ᶜ
  motion : (ℝ × ℝ) → T → Equiv.Perm X
  free : ∀ x ∉ body, (∀ w t, motion w t x = x) ∨ ∃ c, x ∈ demand c
  keeps : ∀ c w, c.protects w.1 w.2 → ∀ t x, x ∈ demand c ∨ x ∉ enlarged c → motion w t x = x

namespace Kernel
variable (A : Kernel T X)

theorem flags [FiniteDimensional ℝ X] (N : LeafColor → Set X)
    (hN : ∀ c, IsCompact (N c)) (hd : Pairwise (fun c d ↦ Disjoint (N c) (N d)))
    (he : ∀ c, Disjoint (N c) (A.enlarged c)) :
    ∃ F : Flags X, ∀ c x, x ∈ A.demand c ∪ A.read '' N c →
      F.val =ᶠ[𝓝 x] fun _ ↦ c.bits := by
  have packed (c : LeafColor) : IsCompact (A.read '' N c) := by
    obtain ⟨g,hg,eqg⟩ := A.complete c
    have eq' : EqOn A.read g (N c) := eqg.mono (fun _ h ↦ disjoint_left.mp (he c) h)
    rw [eq'.image_eq]
    exact (hN c).image hg.continuous
  have cross {c d : LeafColor} (h : c ≠ d) : Disjoint (A.demand c) (A.read '' N d) := by
    apply disjoint_left.mpr
    rintro _ hc ⟨y,hy,rfl⟩
    have eqy := A.read.injective (A.demand_fixed c _ hc)
    exact disjoint_left.mp (he d) hy (A.retained h (eqy ▸ hc))
  apply Flags.exists_colored _ (fun c ↦ (A.compact c).union (packed c))
  intro c d h
  apply disjoint_union_left.mpr
  refine ⟨disjoint_union_right.mpr ⟨A.disjoint h,cross h⟩,disjoint_union_right.mpr ⟨(cross h.symm).symm,?_⟩⟩
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eqy⟩
  exact disjoint_left.mp (hd h) hx ((A.read.injective eqy) ▸ hy)

variable (F : Flags X)

def point (t : T) (x y : X) := A.motion (F.controls (A.read x) (A.read y)) t x

theorem control_swap (x y : X) : F.controls x y = F.controls y x :=
  Prod.ext (eitherFlag_swap F.mark (x,y)).symm (eitherFlag_swap F.peg (x,y)).symm

theorem point_ne (t : T) {x y : X} (h : x ≠ y) : A.point F t x y ≠ A.point F t y x := by
  unfold point
  rw [← control_swap F (A.read x) (A.read y)]
  exact (A.motion _ _).injective.ne h

variable (hd : ∀ c x, x ∈ A.demand c → F.val x = c.bits)

def action : Action T X where
  room := A.body
  point := A.point F
  distinct t := A.point_ne F t
  outside t x hx y := by
    rcases A.free x hx with h | ⟨c,hc⟩
    · exact h _ t
    · apply A.keeps c _ _ t x (Or.inl hc)
      rw [control_swap F]
      exact F.protects ((A.demand_fixed c x hc).symm ▸ hd c x hc) _

theorem across {c : LeafColor} {N : Set X} (hy : ∀ y ∈ N, F.val (A.read y) = c.bits)
    (t : T) {x y : X} (hx : x ∈ A.body) (hn : y ∈ N) : A.point F t x y ∈ A.enlarged c := by
  let w := F.controls (A.read x) (A.read y)
  have h : c.protects w.1 w.2 := F.protects (hy _ hn) _
  change A.motion w t x ∈ A.enlarged c
  by_contra ho
  have eqx := (A.motion w t).injective (A.keeps c w h t _ (Or.inr ho))
  exact ho (eqx.symm ▸ A.inside c hx)

theorem partner {c : LeafColor} {N : Set X} (hy : ∀ y ∈ N, F.val (A.read y) = c.bits)
    (t : T) (x : X) {y z : X} (hy' : y ∈ N) (hz' : z ∈ N) : A.point F t x y = A.point F t x z :=
  congrArg (fun w ↦ A.motion w t x) (F.controls_congr _ ((hy _ hy').trans (hy _ hz').symm))

def transport (e : X ≃ₘ[ℝ] Y) : Kernel T Y where
  body := e '' A.body
  enlarged c := e '' A.enlarged c
  demand c := e '' A.demand c
  inside c := image_mono (A.inside c)
  compact c := (A.compact c).image e.continuous
  disjoint := by
    intro i j h
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    exact disjoint_left.mp (A.disjoint h) hx (e.injective he ▸ hy)
  retained h := image_mono (A.retained h)
  read := (e.toEquiv.symm.trans A.read).trans e.toEquiv
  demand_fixed c := by
    rintro _ ⟨x,hx,rfl⟩
    change e (A.read (e.symm (e x))) = e x
    rw [e.symm_apply_apply,A.demand_fixed c x hx]
  complete c := by
    obtain ⟨g,hg,he⟩ := A.complete c
    refine ⟨e ∘ g ∘ e.symm,e.contDiff.comp (hg.comp e.symm.contDiff),?_⟩
    exact fun y hy ↦ congrArg e (he (x := e.symm y) (fun h ↦ hy ⟨_,h,e.apply_symm_apply y⟩))
  motion w t := (e.toEquiv.symm.trans (A.motion w t)).trans e.toEquiv
  free y hy := by
    rcases A.free (e.symm y) (fun h ↦ hy ⟨_,h,e.apply_symm_apply y⟩) with h | ⟨c,h⟩
    · exact Or.inl fun w t ↦ (congrArg e (h w t)).trans (e.apply_symm_apply y)
    · exact Or.inr ⟨c,_,h,e.apply_symm_apply y⟩
  keeps c w hw t y hy := by
    apply (congrArg e _).trans (e.apply_symm_apply y)
    apply A.keeps c w hw t
    rcases hy with ⟨x,hx,rfl⟩ | h
    · exact Or.inl ((e.symm_apply_apply x).symm ▸ hx)
    · exact Or.inr (fun h' ↦ h ⟨_,h',e.apply_symm_apply y⟩)

end Kernel
end
end Submission.Obl.Surgery__localizedTetrahedronTori.RawAssembly
