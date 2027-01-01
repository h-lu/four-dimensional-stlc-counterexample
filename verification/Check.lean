module

import Solution

/-! External consumer of the finished package. This file is compiled after
the full Lake build. Both examples require the independently written
vector statements from Paper.lean. -/

example : Paper.statement11 := Paper.check11
example : Paper.statement12 := Paper.check12
example : Paper.statement11 := Paper.theorem_1_1
example : Paper.statement12 := Paper.theorem_1_2

#check STLC.theorem_1_1
#check STLC.theorem_1_2
#print Paper.statement11
#print Paper.statement12
#print Paper.endpoints
#print Paper.mixed
#print Paper.jets
#print Paper.b
#print Paper.d
#check Paper.mixed_eq
#check Paper.ball_iff
#check Paper.equations
#check Paper.perturbation
#check Paper.endpoints_eq
#check Paper.radii
#check Paper.check11
#check Paper.check12
#check Paper.theorem_1_1
#check Paper.theorem_1_2

#print axioms STLC.theorem_1_1
#print axioms STLC.theorem_1_2
#print axioms STLC.lower_balls
#print axioms STLC.Peak.section_bound
#print axioms STLC.Sharp.Ready.return_bound
#print axioms STLC.rate_interval
#print axioms Paper.mixed_eq
#print axioms Paper.ball_iff
#print axioms Paper.equations
#print axioms Paper.perturbation
#print axioms Paper.endpoints_eq
#print axioms Paper.radii
#print axioms Paper.check11
#print axioms Paper.check12
#print axioms Paper.theorem_1_1
#print axioms Paper.theorem_1_2
