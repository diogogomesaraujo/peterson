module public import Veil

/-! # Peterson's mutual exclusion algorithm -/

veil module Peterson

type thread

relation flag : thread -> Bool

relation crit : thread -> Bool

individual turn : thread

#gen_state

after_init {
  flag T := false

  crit T := false

  let t :| true
  turn := t
}

/- _Actions_ -/

ghost relation different_threads (t1 t2 : thread) :=
  t1 != t2

action enter_and_give_turn (t1 t2 : thread) {
  require different_threads t1 t2
  require not $ flag t1

  flag t1 := true
  turn := t2
}

ghost relation cant_enter (t : thread) :=
  flag t && turn == t

action wait_and_enter (t1 t2 : thread) {
  require different_threads t1 t2
  require flag t1
  require not $ cant_enter t2

  crit t1 := true
}

action leave_critical_section (t : thread) {
  require crit t

  crit t := false
  flag t := false
}

/- _Invariants_ -/

safety [single_critical_section] crit N && crit M -> N = M

/- _Generating the specification_ -/

#gen_spec

/- _Model Checking with TLA+_ -/

#model_check { thread := Fin 2 } {}

/- _Verifying with SMT_ -/

-- #check_invariants

/- _Verifying traces_ -/

-- sat trace [initial_state] { }

-- sat trace [can_reach_critical_section] {
--   any 3 actions
--   assert (exists n, crit n)
-- }

end Peterson
