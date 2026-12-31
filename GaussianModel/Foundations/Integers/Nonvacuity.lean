import GaussianModel.Foundations.Integers.Main

namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set

section
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

theorem exists_full (D : PrimeDivisors L Nat.Primes) (f : Nat.Primes → Z) (pos : ∀ p, Z.pos (f p) = Real.log p) :
    ∃ θ : Classes D Z, θ.Full ∧ ∀ x, θ.cls x = f x.1 :=
  ⟨⟨univ, fun x => f x.1, .univ, (measurable_from_top (f := f)).comp measurable_fst, fun _ => pos _, 1, exists_pos_eventually_le_window_univ _ one_pos⟩,
    most_iff.2 (by simp), fun _ => rfl⟩

end

theorem cyclotomic {N : ℕ} (n : N ≠ 0) : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Large L) (Θ : Theta L)
    (Z Z' : Flow) (q : Ideles.Onto ℚ Z) (M : Cover Θ Z') (i : Z' →ₜ* Z), (∀ u, q.map u = 1 → u ∈ Ideles.U ℚ N) ∧ Finite Z.ker ∧ Z'.Lie ∧
      Function.Bijective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ ∀ Fr : ℕ → Z', (∀ p, Z'.pos (Fr p) = Real.log p) →
        Tendsto (fun p => placesOver Θ.primes p {v | ¬∃ u ∈ M.act.periods v, IsConj (Fr p) u}) cofinite (𝓝 0) →
          HoldsForMostPlaces Θ.primes fun x => i (Fr x.1) = q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes x.1).1) := by
  obtain ⟨L, _, large, Θ, Z, q, c, primes, lie, ⟨C, k⟩, faithful, ker⟩ := exists_level n
  have fin := GaussianFoundations.Theta.finite_ker q lie
  have := q.isMulCommutative
  let f (p : Nat.Primes) := q.map (Ideles.primeClass (GaussianFoundations.Theta.ratPrimes p).1)
  have pos (p : Nat.Primes) : Z.pos (f p) = Real.log p := GaussianFoundations.Theta.pos_ratPrimes q p
  obtain ⟨θ, full, cls⟩ := exists_full Θ.primes f pos
  have code : θ.IsCode c.A := θ.isCode_of_lipschitz (C := C) pos (by simp [cls]) c.uniformContinuous (c.ht_le.imp fun _ h z => ⟨c.bdl z, h z⟩)
    fun h p => (k h p).mono fun p k z => by replace k := k z 1 le_rfl; rw [pow_one] at k; rw [← pos p, ← primes]; exact k
  obtain ⟨Z', i, M, inj, ip, range, -, -, near⟩ := (theorem3 Θ).symmetries code ⟨1, fun n => (c.ht_pos 1).ne' n.2⟩ full faithful
  have surj : Function.Surjective i := fun u => range.ge (mem_symmetries fun _ g z _ n => c.rk_translate g z n u)
  refine ⟨L, _, inferInstance, inferInstance, large, Θ, Z, Z', q, M, i, ker, fin, ?_, ⟨inj, surj⟩, ip, fun Fr fp lim => ?_⟩
  · obtain ⟨V, m, h⟩ := lie
    refine ⟨i ⁻¹' V, i.continuous.continuousAt.preimage_mem_nhds (by simpa using m), fun S l => ?_⟩
    exact (S.map_eq_bot_iff_of_injective (f := i.toMonoidHom) inj).1 (h _ (by rintro _ ⟨x, s, rfl⟩; exact l s))
  obtain ⟨ε, e, small⟩ := Metric.isOpen_iff.1 ((Z.ker : Set Z).toFinite.sdiff (t := {1})).isClosed.isOpen_compl 1 (by simp)
  have lim := most_le_likely ((likely_iff (Q := fun x => ∃ u ∈ M.act.periods x.2, IsConj (Fr x.1) u)).2 lim)
  rw [most_iff]
  filter_upwards [most_iff.1 (near _ (half_pos e)), lim] with x ⟨_, h⟩ ⟨u, m, conj⟩
  obtain ⟨w, rfl⟩ := isConj_iff.1 conj
  have d := h _ m (by simp [fp])
  rw [map_mul, map_mul, mul_comm' (i w), map_inv, mul_inv_cancel_right, cls] at d
  by_contra ne
  refine small (a := i (Fr x.1) * (f x.1)⁻¹) ?_ ⟨?_, fun h => ne (mul_inv_eq_one.1 h)⟩
  · rw [Metric.mem_ball, ← dist_mul_right _ _ (f x.1), inv_mul_cancel_right, one_mul]; linarith
  · change Z.pos _ = 0; rw [Z.pos_mul, Z.pos_inv, ip, fp, pos, add_neg_cancel]

end GaussianFoundations.Integers
