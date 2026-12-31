import AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.Steps.Part01

noncomputable section
namespace ProPGrothendieck.SO.V
open MulAction Subgroup Topology Filter Function
open scoped Classical
variable {p n : ℕ} {B M : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [AddCommGroup M] {ρ : Representation ℤ B M} {F : Subgroup B} [Fintype (B ⧸ F)]
def nm (a : B ⧸ F → Option (Fin n)) (y : Sc F) : Sc F := ⟨fun q => if a q = none then q.out else y.1 q, fun q => by dsimp only; split_ifs; exacts [q.out_eq, y.2 q]⟩
variable (F n) in
def FixedCosetSectionCell (m : ℕ) := {c : (B ⧸ F → Option (Fin n)) × Sc F // sz c.1 = m ∧ nm c.1 c.2 = c.2}
def ce {m} (a : B ⧸ F → Option (Fin n)) (h : sz a = m) (y : Sc F) : FixedCosetSectionCell n F m := ⟨(a, nm a y), h, Subtype.ext (funext fun q => by simp only [nm]; split_ifs <;> rfl)⟩
omit [TopologicalSpace B] [IsTopologicalGroup B] in
theorem size_comp_smul (b : B) (a : B ⧸ F → Option (Fin n)) : sz (fun q => a (b • q)) = sz a := Finset.card_equiv (toPerm b) (by simp)
omit [TopologicalSpace B] [IsTopologicalGroup B] [Fintype (B ⧸ F)] in
theorem normalize_smul_normalize (b : B) (a : B ⧸ F → Option (Fin n)) (y) : nm (fun q => a (b⁻¹ • q)) (b • nm a y) = nm (fun q => a (b⁻¹ • q)) (b • y) := Subtype.ext (funext fun q => by
  change ite _ _ (b * ite _ _ _) = ite _ _ (b * _); split_ifs <;> rfl)
instance (m) : MulAction B (FixedCosetSectionCell n F m) where
  smul b c := ce (fun q => c.1.1 (b⁻¹ • q)) ((size_comp_smul _ _).trans c.2.1) (b • c.1.2)
  one_smul c := Subtype.ext (show (fun q => c.1.1 (1⁻¹ • q), nm (fun q => c.1.1 (1⁻¹ • q)) (1 • c.1.2)) = _ by simp [c.2.2])
  mul_smul a b c := Subtype.ext (show (fun q => c.1.1 ((a * b)⁻¹ • q), nm (fun q => c.1.1 ((a * b)⁻¹ • q)) ((a * b) • c.1.2)) = (fun q => c.1.1 (b⁻¹ • a⁻¹ • q), nm (fun q => c.1.1 (b⁻¹ • a⁻¹ • q)) (a • nm (fun q => c.1.1 (b⁻¹ • q)) (b • c.1.2))) by
    rw [normalize_smul_normalize a fun q => c.1.1 (b⁻¹ • q)]; simp [mul_smul])
attribute [local irreducible] dd
end ProPGrothendieck.SO.V
