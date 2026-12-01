module public import Veil

/-! # Peterson's mutual exclusion algorithm -/

veil module Peterson

type node

relation flag : node -> Bool

relation crit : node -> Bool

individual turn : node

#gen_state

after_init {
  flag N := false

  crit N := false

  let n :| true
  turn := n
}

/- _Actions_ -/

ghost relation different_nodes (n m : node) :=
  n != m

action enter_and_give_turn (n m : node) {
  require different_nodes n m
  require not $ flag n

  flag n := true
  turn := m
}

ghost relation cant_enter (n : node) :=
  flag n && turn == n

action wait_and_enter (n m : node) {
  require different_nodes n m
  require flag n
  require not $ cant_enter m

  crit n := true
}

action leave_critical_section (n : node) {
  require crit n

  crit n := false
  flag n := false
}

/- _Invariants_ -/

safety [single_critical_section] crit N && crit M -> N = M

/- _Generating the Specification_ -/

#gen_spec

/- _Model Checking with TLA+_ -/

#model_check { node := Fin 2 } {}

/- _Verifying with SMT_ -/

-- #check_invariants

-- sat trace [initial_state] { }

-- sat trace [can_reach_critical_section] {
--   any 3 actions
--   assert (exists n, crit n)
-- }

end Peterson
