/- Worked examples for `delete_iff` and `files_ok`, on `before` (`Plan.lean`, section 10). -/
import Plan
namespace Plans
/-- What `delete_iff` asks for, as a test on the list. -/
theorem delete_ok {E : Env} (w : WF E) (keep : Name → Bool) (h : E.all fun r => !keep r.1 || r.2.all keep) : WF (E.filter fun r => keep r.1) :=
  (delete_iff w keep).2 fun n d e k => by have := List.all_eq_true.1 h _ (mem_of_find e); simpa [k] using this
/-- `7` and `4` are named by nobody, `2` only by `4`: all three may go, and five are left. -/
example : WF (before.filter fun r => (![2, 4, 7].contains r.1)) ∧ (before.filter fun r => (![2, 4, 7].contains r.1)).map (·.1) = [5, 3, 1, 6, 0] :=
  ⟨delete_ok before_wf (fun c => ![2, 4, 7].contains c) (by decide +kernel), by decide +kernel⟩
/-- `2` without `4`, or `3`, which the proofs of `5` and `7` name: what is left does not compile. -/
example : ¬ WF (before.filter fun r => r.1 != 2) := fun w => absurd ((delete_iff before_wf (· != 2)).1 w 4 _ rfl rfl) (by decide +kernel)
example : ¬ WF (before.filter fun r => r.1 != 3) := fun w => absurd ((delete_iff before_wf (· != 3)).1 w 5 _ rfl rfl) (by decide +kernel)
/-- `4` stands alone in file 3, which imports only file 0. -/
def G : Files := ⟨[(0, 0, 1), (6, 0, 2), (1, 0, 3), (2, 0, 4), (3, 1, 1), (4, 3, 1), (5, 2, 1), (7, 2, 2)], [(2, 1), (1, 0), (3, 0)]⟩
/-- `4` shall cite `3`: a new need, of file 3 for file 1, which no old import gives. The old imports and this one fit into one order. -/
example : ∃ rank : Nat → Nat, rank 1 < rank 2 ∧ rank 0 < rank 1 ∧ rank 0 < rank 3 ∧ rank 1 < rank 3 := by
  obtain ⟨rank, h, h'⟩ := files_ok (p := { cites := [(4, 3)] }) (frozen := [5]) (F := G) (E := before) (by decide +kernel)
  refine ⟨rank, h (2, 1) (by decide), h (1, 0) (by decide), h (3, 0) (by decide), ?_⟩
  have := h' (4, .th (.const 2) (.const 3)) (by decide +kernel) 3 (by decide)
  rcases this with h | ⟨h, _⟩
  · exact h
  · exact absurd h (by decide)
/-- The same plan where file 1 needs file 3 already: refused, for the files alone. -/
example : alarms { cites := [(4, 3)] } [5] { G with imports := (1, 3) :: G.imports } before = ⟨false, false, false, false, false, false, true, false⟩ := by decide +kernel
/-- The two tests added after the comparison: rows in a circle, and an axiom taken for a proof. -/
example : (alarms { into := [(1, 2), (2, 1)] } [5] F before).gone ∧ (alarms { moved := [(3, 6)] } [] F [(3, .th (.const 0) (.const 6)), (6, .ax (.const 0)), (0, .ax (.sort 0))]).differ := by decide +kernel
end Plans
