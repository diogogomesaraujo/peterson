module

public import Veil

/-!
# Peterson's mutual exclusion algorithm

A concurrent programming algorithm for mutual exclusion
that allows two or more processes to share a single-use
resource without conflict, using only shared memory for
communication.
-/

veil module Peterson

/-!
The type that represents a thread and his running state
machine.
-/
type thread

/-!
_State_

Mappings of threads to their state (e.g. if they are
in a critical section).
-/

/-!
A boolean type that says if a thread wants to enter a
critical section.
-/
relation flag : thread -> Bool

/-!
A boolean type that says if a thread is in a critical
section.
-/
relation crit : thread -> Bool

/-!
Global mutable variable that says whose turn it is to
enter the critical section.
-/
individual turn : thread

/-!
Generates the state of the threads.
-/
#gen_state

/-!
_Conditions_

Mappings of threads to their state (e.g. if they are
in a critical section).
-/

/-!
A condition that tells if two threads are different.
-/
ghost relation different_threads (t1 t2 : thread) :=
  t1 != t2

/-!
A condition that tells if a thread is blocking the other
one
-/
ghost relation cant_enter (t : thread) :=
  flag t && turn == t

/- _Actions_ -/

/-!
An action that defines the initial state of each thread.
-/
after_init {
  flag T := false

  crit T := false

  let t :| true
  turn := t
}

/-!
An action where a thread t1 announces that it wants to
enter the critical section and gives the turn to t2.
-/
action enter_and_give_turn (t1 t2 : thread) {
  require different_threads t1 t2
  require not $ flag t1

  flag t1 := true
  turn := t2
}

/-!
An action where a thread t1 that wants to enter does so,
once t2 is not blocking it.
-/
action wait_and_enter (t1 t2 : thread) {
  require different_threads t1 t2
  require flag t1
  require not $ cant_enter t2

  crit t1 := true
}

/-!
An action where a thread leaves the critical section and
stops wanting to enter.
-/
action leave_critical_section (t : thread) {
  require crit t

  crit t := false
  flag t := false
}

/- _Properties_ -/

/-!
Only one thread can be in the critical section at any
time (mutual exclusion).
-/
safety [single_critical_section] crit N && crit M -> N = M

/- _Generating the specification_ -/

set_option veil.smt.trust false
#gen_spec

/- _Model Checking with TLA+_ -/

#model_check { thread := Fin 2 } { }

/- _Verifying with SMT_ -/

-- #check_invariants

/- _Verifying traces_ -/

-- sat trace [initial_state] { }

-- sat trace [can_reach_critical_section] {
--   any 3 actions
--   assert (exists n, crit n)
-- }

end Peterson
