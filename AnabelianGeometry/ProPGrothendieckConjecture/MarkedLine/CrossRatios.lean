import AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine
import AnabelianGeometry.ProPGrothendieckConjecture.HigherDimensionalSources.PlacesOverRationalPoint
import AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Main

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField
section
variable {Q : Type} [Group Q] {c d e : Q → Q}
theorem DifferByInner.symm : DifferByInner c d → DifferByInner d c := fun ⟨q, h⟩ => ⟨q⁻¹, fun y => by rw [h]; group⟩
theorem DifferByInner.trans : DifferByInner c d → DifferByInner d e → DifferByInner c e := fun ⟨q, h⟩ ⟨r, g⟩ => ⟨r * q, fun y => by rw [g, h]; group⟩
variable {p : ℕ} [Fact p.Prime] [TopologicalSpace Q] {n : ℕ} {x : Fin n → Q} {k κ : Type} [Field k] [Field κ] [Algebra k κ]
theorem MarkedOuterAction.io (A : MarkedOuterAction p x k κ) {e f} (h : A.π e = A.π f) : DifferByInner (A.ρ e) (A.ρ f) := let ⟨q, o⟩ := A.inn (f * e⁻¹) (by simp [h]); ⟨q, fun y => by simpa using o (A.ρ e y)⟩
theorem hasKummerValue_unique {ζ r : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) (r0 : ∀ m, r m ≠ 0) {t u σ} (a : Km p ζ t σ r) (b : Km p ζ u σ r) : t = u := PadicInt.ext_of_toZModPow.1 fun m =>
  ZMod.val_injective _ ((h m).1.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) (mul_right_cancel₀ (r0 m) ((a m).symm.trans (b m))))
omit [Fact p.Prime] in
theorem IsCompatiblePrimitiveRootSystem₄.map {κ' : Type} [Field κ'] (f : κ →+* κ') {ζ : ℕ → κ} (h : IsCompatiblePrimitiveRootSystem₄ p ζ) : IsCompatiblePrimitiveRootSystem₄ p fun m => f (ζ m) := fun m => ⟨(h m).1.map_of_injective f.injective, by rw [← map_pow, (h m).2]⟩
end
section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {V : ValuationSubring Ω}
variable (V) in
def HasValueAtPlace₄ (f : Ω) (c : K) : Prop := V.valuation (f - algebraMap K Ω c) < 1
theorem hasValueAtPlace_algebraMap_const (c : K) : HasValueAtPlace₄ V (algebraMap K Ω c) c := by simp [HasValueAtPlace₄]
variable {f g : Ω} {c d : K}
theorem HasValueAtPlace₄.sub (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f - g) (c - d) := by
  rw [HasValueAtPlace₄, (algebraMap K Ω).map_sub, sub_sub_sub_comm]; exact V.valuation.map_sub_lt a b
variable (h : IsPlaceTrivialOnConstants K V)
include h
theorem HasValueAtPlace₄.le (a : HasValueAtPlace₄ V f c) : V.valuation f ≤ 1 := by
  simpa using V.valuation.map_add_le (le_of_lt a) (V.valuation_le_one ⟨_, h.2 _ (isAlgebraic_algebraMap c)⟩)
theorem HasValueAtPlace₄.mul (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V g d) : HasValueAtPlace₄ V (f * g) (c * d) := by
  rw [HasValueAtPlace₄, show f * g - algebraMap K Ω (c * d) = (f - algebraMap K Ω c) * g + (g - algebraMap K Ω d) * algebraMap K Ω c by rw [map_mul]; ring]
  exact V.valuation.map_add_lt (by rw [map_mul]; exact mul_lt_one_of_lt_of_le a (b.le h)) (by rw [map_mul]; exact mul_lt_one_of_lt_of_le b ((hasValueAtPlace_algebraMap_const c).le h))
theorem HasValueAtPlace₄.uniq (a : HasValueAtPlace₄ V f c) (b : HasValueAtPlace₄ V f d) : c = d := sub_eq_zero.1 (HigherDimensionalSources.eq_zero_of_valuation_algebraMap_lt_one₂ (fun c => h.2 _ (isAlgebraic_algebraMap c)) (by simpa [HasValueAtPlace₄, -map_sub] using a.sub b))
theorem HasValueAtPlace₄.one (a : HasValueAtPlace₄ V f c) (o : c ≠ 0) : V.valuation f = 1 := (a.le h).eq_of_not_lt fun l => o (a.uniq h (by simpa [HasValueAtPlace₄] using l))
theorem HasValueAtPlace₄.div (a : HasValueAtPlace₄ V f (c * d)) (b : HasValueAtPlace₄ V g d) (o : d ≠ 0) : HasValueAtPlace₄ V (f / g) c := by
  have e := b.one h o
  rw [HasValueAtPlace₄, div_sub' (by rintro rfl; simp at e), map_div₀, e, div_one]
  simpa [HasValueAtPlace₄, mul_comm] using a.sub ((hasValueAtPlace_algebraMap_const c).mul h b)
end
end ProPGrothendieck.MarkedLine
end

noncomputable section
namespace ProPGrothendieck.MarkedLine
open IntermediateField Filter
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {n : ℕ} {x : Fin n → Q}
  (g1 : G1) (mk : IsProPPuncturedSphereGroup p x) (hP : ∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e)
section
include g1 mk hP
theorem kummerInvariant_eq_of_differByInner {i i' j k} (o : MarkIndicesDistinct i i' j k) {c : MulAut Q} {a d} (s : PreservesMarks p x c a) : DifferByInner c d → ka p x i i' j k d = ka p x i i' j k c := by
  rintro ⟨q, e⟩
  obtain ⟨g, l, -, -, t, h⟩ := g1 p Q n x mk hP
  obtain ⟨l, u⟩ := (l j k).exists
  rw [show d = (MulAut.conj q * c :) from funext e, (h i i' j k o).2.1 _ _ _ _ (t q) s, (h i i' j k o).1 _ 1 (fun _ => q) l (fun m => let ⟨_, e, a, b, _⟩ := (g (x m) 1).exists
    ⟨e, a, b, by simp [b, mul_assoc]⟩) u]
  simp
theorem ka_eq_zero_of_degenerate {i i' j k} (o : MarkIndicesDistinct i i' j k) {c : MulAut Q} {a} (s : PreservesMarks p x c a) (e : i = i' ∨ j = k ∨ DifferByInner id c) : ka p x i i' j k c = 0 := by
  obtain ⟨g, l, -, -, t, h⟩ := g1 p Q n x mk hP
  obtain ⟨u, w⟩ := s.2
  obtain rfl | rfl | e := e
  · obtain ⟨l, v⟩ := (l j k).exists
    rw [(h _ _ j k o).1 _ _ _ l w v, sub_self]
  · rw [(h _ _ _ _ o).1 _ _ _ 1 w ⟨continuous_const, by simp⟩]; simp
  have t := map_one (MulAut.conj (G := Q)) ▸ t 1
  simpa [kummerInvariant_eq_of_differByInner g1 mk hP o t e] using (h _ _ _ _ o).2.1 _ _ _ _ t t
theorem exists_cc_eq_ka {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {F : IntermediateField K Ω} [Algebra.IsAlgebraic F Ω] (A : MarkedOuterAction p x F Ω) {i i' j k} (o : MarkIndicesDistinct i i' j k) :
    ∃ c, IsCyclotomicCocycle p c ∧ ∀ e, c (A.π e) = ka p x i i' j k (A.ρ e) := by
  obtain ⟨-, h1, h2⟩ := (g1 p Q n x mk hP).2.2.2.2.2 _ _ _ _ o
  obtain ⟨c, e⟩ : ∃ c : (Ω ≃ₐ[F] Ω) → ℤ_[p], ∀ e, c (A.π e) = ka p x i i' j k (A.ρ e) :=
    ⟨fun s => ka p x i i' j k (A.ρ (A.πs s).choose), fun e => kummerInvariant_eq_of_differByInner g1 mk hP o (A.st e) (A.io (A.πs _).choose_spec.symm)⟩
  exact ⟨c, ⟨(A.πc.isClosedMap.isQuotientMap A.πc A.πs).continuous_iff.2 ((h2 _ A.ρ (fun t => ⟨_, A.st t⟩) fun q => A.ρc.comp (.prodMk_left q)).congr fun t => (e t).symm),
    A.πs.forall₂.2 fun s t => by rw [← map_mul, e, e, e, map_mul, h1 _ _ _ _ (A.st s) (A.st t)]⟩, e⟩
end
variable {K Ω : Type} [NormedField K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {F : IntermediateField K Ω} {D : Set (ValuationSubring F)}
  {V : ℕ → ValuationSubring Ω} {W : ValuationSubring Ω} (cv : Cv F D) (lm : RationalPointsTendTo F D V W)
include cv lm
end ProPGrothendieck.MarkedLine
