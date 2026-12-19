import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

namespace FourDimensionalSTLC

open MeasureTheory

noncomputable section

abbrev State := Fin 4 → ℝ
abbrev Control := Fin 2 → ℝ

@[simp] def x (p : State) : ℝ := p 0
@[simp] def y (p : State) : ℝ := p 1
@[simp] def h (p : State) : ℝ := p 2
@[simp] def z (p : State) : ℝ := p 3

def qPlus (p : State) : ℝ := 2 * x p * h p + y p
def qMinus (p : State) : ℝ := 2 * x p * h p + 4 * y p
def squareCost (u : ℝ) (p : State) : ℝ :=
  ((1 + u) / 2) * (qPlus p)^2 + ((1 - u) / 2) * (qMinus p)^2

def baseDrift (p : State) : State :=
  ![0, h p, 0, (qPlus p)^2 / 2 + (qMinus p)^2 / 2 - (x p)^2 * (y p)^2]
def controlOne (p : State) : State :=
  ![1, 0, 0, (qPlus p)^2 / 2 - (qMinus p)^2 / 2]
def controlTwo (_p : State) : State := ![0, 0, 1, 0]
def ez : State := ![0, 0, 0, 1]
def pertDrift (k : ℕ) (p : State) : State :=
  baseDrift p + (if k = 0 then 0 else (x p)^(2*k)) • ez

def rhs (k : ℕ) (p : State) (u v : ℝ) : State :=
  pertDrift k p + u • controlOne p + v • controlTwo p

/-- The measurable bounded controls from the paper. The bound is imposed almost everywhere
on the time interval, so changing a control on a null set is immaterial. -/
def admissible (u : ℝ → ℝ) (v : ℝ → ℝ) (T : ℝ) : Prop :=
  AEStronglyMeasurable u volume ∧ AEStronglyMeasurable v volume ∧
    ∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → (|u t| ≤ 1 ∧ |v t| ≤ 1)

/-- An absolutely continuous trajectory, recorded coordinatewise, satisfying the vector
ODE almost everywhere on `(0,T]`. This is the standard Carathéodory notion used in §1. -/
structure Trajectory (k : ℕ) (T : ℝ) where
  path : ℝ → State
  initial : path 0 = 0
  ac : ∀ i : Fin 4, AbsolutelyContinuousOnInterval (fun t => path t i) 0 T
  controlU : ℝ → ℝ
  controlV : ℝ → ℝ
  controls : admissible controlU controlV T
  equation : ∀ᵐ t ∂volume, t ∈ Set.Ioc 0 T →
    ∀ i : Fin 4, HasDerivAt (fun s => path s i) (rhs k (path t) (controlU t) (controlV t) i) t

namespace Trajectory

instance : CoeFun (Trajectory k T) (fun _ => ℝ → State) := ⟨Trajectory.path⟩

def endpoint (γ : Trajectory k T) : State := γ.path T

def reachable (k : ℕ) (T : ℝ) : Set State :=
  {p | ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ T ∧ ∃ γ : Trajectory k τ, γ.endpoint = p}

def reachesInExactly (k : ℕ) (T : ℝ) : Set State :=
  {p | ∃ γ : Trajectory k T, γ.endpoint = p}

def stlc (k : ℕ) : Prop := ∀ T > 0, (0 : State) ∈ interior (reachable k T)

end Trajectory

lemma rhs_apply (k : ℕ) (p : State) (u v : ℝ) :
    rhs k p u v 3 = squareCost u p - (x p)^2*(y p)^2 + (if k = 0 then 0 else (x p)^(2*k)) := by
  by_cases hk : k = 0 <;> simp [hk, rhs, pertDrift, baseDrift, controlOne, controlTwo, ez,
    squareCost, smul_eq_mul] <;> ring

lemma rhs_x (k : ℕ) (p : State) (u v : ℝ) : rhs k p u v 0 = u := by
  by_cases hk : k = 0 <;> simp [hk, rhs, pertDrift, baseDrift, controlOne, controlTwo, ez]

lemma rhs_y (k : ℕ) (p : State) (u v : ℝ) : rhs k p u v 1 = h p := by
  by_cases hk : k = 0 <;> simp [hk, rhs, pertDrift, baseDrift, controlOne, controlTwo, ez]

lemma rhs_h (k : ℕ) (p : State) (u v : ℝ) : rhs k p u v 2 = v := by
  by_cases hk : k = 0 <;> simp [hk, rhs, pertDrift, baseDrift, controlOne, controlTwo, ez]

lemma first_three_coordinates (k : ℕ) (p : State) (u v : ℝ) :
    (rhs k p u v 0, rhs k p u v 1, rhs k p u v 2) = (u, h p, v) := by
  simp [rhs_x, rhs_y, rhs_h]

/-- The added monomial has no nonzero one-variable derivative at the origin below
its degree. This is the scalar calculation used in the total-order jet check. -/
lemma monomial_iteratedDeriv_zero (k n : ℕ) (hn : n < 2*k) :
    iteratedDeriv n (fun t : ℝ => t^(2*k)) 0 = 0 := by
  rw [iteratedDeriv_pow]
  have hsub : 2*k - n ≠ 0 := Nat.sub_ne_zero_of_lt hn
  simp [hsub]

lemma monomial_jet_degree (k N : ℕ) (hkn : 2*k > N) :
    ∀ n ≤ N, iteratedDeriv n (fun t : ℝ => t^(2*k)) 0 = 0 := by
  intro n hn
  exact monomial_iteratedDeriv_zero k n (lt_of_le_of_lt hn hkn)

end
end FourDimensionalSTLC
