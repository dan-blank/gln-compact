import ArtinConjecture.AllFields.EveryField.Analysis.Bernstein.Words
noncomputable section
namespace ArtinAllFields.EF.An.IsUnif
open ArtinSoluble ArtinSoluble.L IwahoriModuleEnd Bern
variable {p N q : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {ϖ : Kˣ} (h : IsUnif ϖ q) {i j : Fin N}
include h

theorem X_mul_U (i : Fin N) : X ϖ q i * U N ϖ (i + 1) = q ^ i.rev.1 • U N ϖ i := (X_eq h i).1
theorem X_mem_ring_intg (i : Fin N) : X ϖ q i ∈ ring (intg K N) := 
  (X_spec h _ (fun _ _ _ _ => T_in (mo_mem_intg h fun _ => le_rfl)) (T_in (mo_mem_intg h fun _ => by positivity))).1
theorem X_mem (hi : i ≠ 0) : X ϖ q i ∈ ring (mon K N) := by
  have l : (0 : Fin N).1 < i.1 := Fin.pos_iff_ne_zero.2 hi
  exact (X_spec h _ (fun _ _ e _ => ts_mem_ring_mon h e (by omega)) (T_in (mo_mem_mon h (fun _ => by positivity) (Fin.ext (if_pos l)) (if_neg l.ne)))).1
theorem X_comm (i j : Fin N) : Commute (X ϖ q i) (X ϖ q j) := by
  apply comm_X h <;> exact (comm_X h (U_comm (Bern.lt_one h).le _ _) (U_comm (Bern.lt_one h).le _ _)).symm
theorem X_comm_U (i : Fin N) (j) : Commute (X ϖ q i) (U N ϖ j) := (comm_X h (U_comm (Bern.lt_one h).le _ _) (U_comm (Bern.lt_one h).le _ _)).symm

theorem exists_swap (e : i.1 + 1 = j) : ∃ τ ∈ ring (intg K N), (i ≠ 0 → τ ∈ ring (mon K N)) ∧
    (∀ k, τ * X ϖ q k = X ϖ q (Equiv.swap i j k) * τ) ∧ (∀ k ≠ j.1, Commute τ (U N ϖ k)) ∧
    τ * τ = (q • X ϖ q i - X ϖ q j) * (q • X ϖ q j - X ϖ q i) := by
  obtain ⟨τ, m, c, a, b, s⟩ := exists_tau (reg h) (h.X_comm i j) (ts_mul_X_mul_ts h e) (ts_quadratic_relation h e)
  have u (k) (n : k ≠ j.1) := c _ (h.X_comm_U i k) (h.X_comm_U j k) (commute_ts_U h e n)
  refine ⟨τ, m _ (h.X_mem_ring_intg i) (h.X_mem_ring_intg j) (T_in (mo_mem_intg h fun _ => le_rfl)),
    fun n => m _ (h.X_mem n) (h.X_mem (by rintro rfl; simp at e)) (ts_mem_ring_mon h e n), fun k => ?_, u, s⟩
  rw [Equiv.swap_apply_def]; split_ifs with x y
  · rwa [x]
  · rwa [y]
  · exact comm_X h (u _ (by omega)) (u _ (by omega))

theorem exists_perm (π : Equiv.Perm (Fin N)) : ∃ τ ∈ ring (intg K N), ∃ τ' ∈ ring (intg K N), Commute τ τ' ∧
    (∀ k, τ * X ϖ q k = X ϖ q (π k) * τ ∧ τ' * X ϖ q (π k) = X ϖ q k * τ') ∧
    τ * τ' ∈ Submonoid.closure {x | ∃ i j : Fin N, i ≠ j ∧ x = q • X ϖ q i - X ϖ q j} := 
  Bern.exists_perm _ h.X_mem_ring_intg h.X_comm (fun _ _ e => let ⟨τ, m, _, a, _, b⟩ := h.exists_swap e; ⟨τ, m, a, b⟩) π

end ArtinAllFields.EF.An.IsUnif
