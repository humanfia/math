import Mathlib

open Matrix Function Real

/--
Let $S$ be a class of functions from $[0, \infty)$ to $[0, \infty)$ that satisfies:
\begin{itemize}
\item[(i)]
The functions $f_1(x) = e^x - 1$ and $f_2(x) = \ln(x+1)$ are in $S$;
\item[(ii)]
If $f(x)$ and $g(x)$ are in $S$, the functions $f(x) + g(x)$ and $f(g(x))$ are in $S$;
\item[(iii)]
If $f(x)$ and $g(x)$ are in $S$ and $f(x) \geq g(x)$ for all $x \geq 0$, then the function
$f(x) - g(x)$ is in $S$.
\end{itemize}
Prove that if $f(x)$ and $g(x)$ are in $S$, then the function $f(x) g(x)$ is also in $S$.
-/
theorem putnam_2012_b1
(S : Set (Set.Ici (0 : ℝ) → ℝ))
(rngS : ∀ f ∈ S, ∀ x : Set.Ici (0 : ℝ), f x ∈ Set.Ici (0 : ℝ))
(f1 : Set.Ici (0 : ℝ) → ℝ)
(hf1 : f1 = fun (x : Set.Ici (0 : ℝ)) ↦ exp x - 1)
(f2 : Set.Ici (0 : ℝ) → ℝ)
(hf2 : f2 = fun (x : Set.Ici (0 : ℝ)) ↦ Real.log (x + 1))
(hf1mem : f1 ∈ S)
(hf2mem : f2 ∈ S)
(hsum : ∀ f ∈ S, ∀ g ∈ S, (fun x ↦ (f x) + (g x)) ∈ S)
(hcomp : ∀ f ∈ S, ∀ g ∈ S, ∀ gnneg : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ), ((∀ x : Set.Ici (0 : ℝ), g x = gnneg x) → (fun x ↦ f (gnneg x)) ∈ S))
(hdiff : ∀ f ∈ S, ∀ g ∈ S, (∀ x : Set.Ici (0 : ℝ), f x ≥ g x) → (fun x ↦ (f x) - (g x)) ∈ S)
: (∀ f ∈ S, ∀ g ∈ S, (fun x ↦ (f x) * (g x)) ∈ S) :=
by
  intro f hf g hg
  let fnn : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun x => ⟨f x, rngS f hf x⟩
  let gnn : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun x => ⟨g x, rngS g hg x⟩
  let logf : Set.Ici (0 : ℝ) → ℝ := fun x => f2 (fnn x)
  let logg : Set.Ici (0 : ℝ) → ℝ := fun x => f2 (gnn x)
  have hlogf : logf ∈ S := by
    change (fun x => f2 (fnn x)) ∈ S
    exact hcomp f2 hf2mem f hf fnn (by intro x; rfl)
  have hlogg : logg ∈ S := by
    change (fun x => f2 (gnn x)) ∈ S
    exact hcomp f2 hf2mem g hg gnn (by intro x; rfl)
  let logs : Set.Ici (0 : ℝ) → ℝ := fun x => logf x + logg x
  have hlogs : logs ∈ S := by
    change (fun x => logf x + logg x) ∈ S
    exact hsum logf hlogf logg hlogg
  let logsNN : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ) := fun x => ⟨logs x, rngS logs hlogs x⟩
  let big : Set.Ici (0 : ℝ) → ℝ := fun x => f1 (logsNN x)
  have hbig : big ∈ S := by
    change (fun x => f1 (logsNN x)) ∈ S
    exact hcomp f1 hf1mem logs hlogs logsNN (by intro x; rfl)
  let sumfg : Set.Ici (0 : ℝ) → ℝ := fun x => f x + g x
  have hsumfg : sumfg ∈ S := by
    change (fun x => f x + g x) ∈ S
    exact hsum f hf g hg
  have hbig_eval : ∀ x : Set.Ici (0 : ℝ), big x = (f x + 1) * (g x + 1) - 1 := by
    intro x
    have hf_nonneg : 0 ≤ f x := by simpa using (rngS f hf x)
    have hg_nonneg : 0 ≤ g x := by simpa using (rngS g hg x)
    have hf_pos : 0 < f x + 1 := by linarith
    have hg_pos : 0 < g x + 1 := by linarith
    simp [big, logsNN, logs, logf, logg, fnn, gnn, hf1, hf2,
      Real.exp_add, Real.exp_log hf_pos, Real.exp_log hg_pos]
  have hbig_ge_sum : ∀ x : Set.Ici (0 : ℝ), big x ≥ sumfg x := by
    intro x
    have hf_nonneg : 0 ≤ f x := by simpa using (rngS f hf x)
    have hg_nonneg : 0 ≤ g x := by simpa using (rngS g hg x)
    rw [hbig_eval x]
    dsimp [sumfg]
    nlinarith [mul_nonneg hf_nonneg hg_nonneg]
  have hprod_mem : (fun x => big x - sumfg x) ∈ S :=
    hdiff big hbig sumfg hsumfg hbig_ge_sum
  convert hprod_mem using 1
  ext x
  rw [hbig_eval x]
  dsimp [sumfg]
  ring
