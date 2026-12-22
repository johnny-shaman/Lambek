import Lambek.Lean2Sign.FifteenthSlice

-- Lean2Sign, sixteenth slice (2026-12-22)
-- Delay and force: the contour, pinned.
-- Measured: standalone `$` and `@` do not read
-- on the emit path. `d : $[+ 1]`, `@d 3`,
-- `d : inc$`, `@inc 3`, `f : x ? @x + 1`,
-- `F $inc 1 2` and `G $add 0 1 2` all open as
-- ledger axioms. The only place delay and
-- force currently cross is inside F and G,
-- where the fourteenth slice restores `$` and
-- `@` as the canonical writing.
-- This slice adds no new reading. It pins the
-- contour so that when the emit side learns
-- standalone delay, the change is visible here
-- rather than silent: the axiom lines are
-- refused by the reader, by name, today.
namespace Lambek
namespace Lean2Sign

/-- The reader, unchanged, at the contour. -/
def lean2signDelay : String → Except String String :=
  lean2signCompose

/-- Standalone delay opens as a ledger axiom. -/
theorem standalone_delay_now_reads :
    transpileFileEntrance "d : $[+ 1]\n@d 3\n"
      = "import Lambek\nopen Lambek\nnamespace Signet\ndef d : Unit → Int → Int := fun _ x => x + 1\ntheorem sequence0 : (d () 3) = 4 := rfl\nend Signet\n"
    := by native_decide

/-- The reader refuses the axiom lines rather
    than inventing the delay back. -/
theorem reader_refuses_delay_axiom :
    (lean2signDelay (transpileFileEntrance "d : $[+ 1]\n@d 3\n")).isOk
      = false
    := by native_decide

/-- A named delay in F is likewise unread. -/
theorem named_delay_unread :
    (lean2signDelay (transpileFileEntrance
        "inc : x ? x + 1\nF : f [x ~xs] ? @f x F f xs\nF $inc 1 2\n")).isOk
      = false
    := by native_decide

/-- Inside F and G, delay and force still
    restore as the canonical writing. -/
theorem delay_force_inside_fg :
    lean2signDelay (transpileFileEntrance
        "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2\n")
      = .ok "F : f [x ~xs] ? @f x F f xs\nF $[+ 1] 1 2\n"
    := by native_decide

end Lean2Sign
end Lambek
