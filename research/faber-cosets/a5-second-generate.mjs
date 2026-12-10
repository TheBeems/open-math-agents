import {readFileSync, writeFileSync} from "node:fs";

const certificate = JSON.parse(readFileSync(new URL("a5-63-slp.json", import.meta.url), "utf8"));
const {nodes, sharpRows, graph} = certificate;
const {vertexRepresentatives, h, s} = graph;
const size = vertexRepresentatives.length;
const vertices = Array.from({length: size}, (_, i) => i);

function inverse(permutation) {
  const result = Array(permutation.length);
  for (const [i, x] of permutation.entries()) {
    if (!Number.isInteger(x) || x < 0 || x >= result.length || result[x] !== undefined) {
      throw new Error("Expected a permutation table");
    }
    result[x] = i;
  }
  return result;
}

function compose(left, right) {
  return right.map(x => left[x]);
}

function leanArray(entries) {
  return "#[" + entries.join(", ") + "]";
}

const operations = {
  id: () => [".one", vertices],
  A: () => [".generator 0", nodes[1].table],
  B: () => [".generator 1", nodes[2].table],
  mul: ([j, k]) => [`.product ${j} ${k}`, compose(nodes[j].table, nodes[k].table)],
  inv: ([j]) => [`.inverse ${j}`, inverse(nodes[j].table)]
};

const leanRows = nodes.map(({op, args, table}, i) => {
  inverse(table);
  if (table.length !== size || args.some(j => !Number.isInteger(j) || j < 0 || j >= i)) {
    throw new Error("Invalid program row " + i);
  }
  const [operation, computed] = operations[op](args);
  if (table.some((x, j) => x !== computed[j])) {
    throw new Error("Table disagrees with its operation on row " + i);
  }
  return "  ⟨" + operation + ", " + leanArray(table) + "⟩";
});
if (size !== 30 || sharpRows.length !== size || sharpRows.slice(0, 3).join(",") !== "0,1,2") {
  throw new Error("Unexpected marked family");
}

const inverseAddress = vertices.map(x => inverse(sharpRows.map(i => nodes[i].table[x])));
const numberedCosets = new Map(vertexRepresentatives.flatMap((representative, i) =>
  [[representative.join(), i], [compose(representative, h).join(), i]]
));
if (numberedCosets.size !== 60) throw new Error("The coset atlas must contain 60 distinct members");
for (const [v, representative] of vertexRepresentatives.entries()) {
  const actual = [compose(representative, s), compose(compose(representative, h), s)]
    .map(g => numberedCosets.get(g.join()));
  const listed = [nodes[1].table[v], nodes[2].table[v]];
  if (actual.some(u => !listed.includes(u)) || new Set(actual).size !== 2) {
    throw new Error("Mismatch in coset adjacency at vertex " + v);
  }
}

const makeTable = (name, table, n) =>
  `private def ${name} : Array (Fin ${n}) := ${leanArray(table)}`;

const rowChunks = [];
for (let start = 0; start < leanRows.length; start += 16) {
  rowChunks.push(leanRows.slice(start, start + 16));
}
const chunkName = index => "programPart" + index;
const programData = rowChunks.map((part, i) =>
  "private def " + chunkName(i) + " : Array (Row 30) := #[\n" + part.join(",\n") + "]"
).join("\n\n");

const header = `import OMAReductions.R_arxiv_2509_13432_R1
import Mathlib

/-!
# A sharply transitive family for Faber’s second 30-vertex coset digraph

Source: https://arxiv.org/pdf/2509.13432v2, §6.3, h = (0 1)(2 3) and s = (0 1 2 3 4).
The program and indexed table are generated from the audited a5-63-slp.json.
Uses the generic permutation certificate verifier and the word-realization lemma.
-/

namespace FaberA5Second

open FaberPermutationCertificate
open OMA.S_arxiv_2509_13432

set_option maxHeartbeats 0
set_option maxRecDepth 8192

local instance : DecidableEq (Equiv.Perm (Fin 5)) :=
  fun p q => decidable_of_iff (∀ x : Fin 5, p x = q x)
    ⟨fun h => Equiv.ext h, fun h x => congrArg (fun f : Equiv.Perm (Fin 5) => f x) h⟩

private def makePerm {n : ℕ} (f g : Fin n → Fin n)
    (hl : agrees (g ∘ f) id = true) (hr : agrees (f ∘ g) id = true) :
    Equiv.Perm (Fin n) where
  toFun := f
  invFun := g
  left_inv := agrees_sound hl
  right_inv := agrees_sound hr

${makeTable("aTable", nodes[1].table, size)}
${makeTable("aInverse", inverse(nodes[1].table), size)}
${makeTable("bTable", nodes[2].table, size)}
${makeTable("bInverse", inverse(nodes[2].table), size)}
${makeTable("involutionTable", h, 5)}
${makeTable("stepTable", s, 5)}
${makeTable("stepInverse", inverse(s), 5)}

private def A : Equiv.Perm (Fin 30) :=
  makePerm (arrayMap aTable) (arrayMap aInverse) (by decide +kernel) (by decide +kernel)

private def B : Equiv.Perm (Fin 30) :=
  makePerm (arrayMap bTable) (arrayMap bInverse) (by decide +kernel) (by decide +kernel)

def factors (i : Fin 2) : Equiv.Perm (Fin 30) :=
  if i = 0 then A else B

def involution : Equiv.Perm (Fin 5) :=
  makePerm (arrayMap involutionTable) (arrayMap involutionTable)
    (by decide +kernel) (by decide +kernel)

def step : Equiv.Perm (Fin 5) :=
  makePerm (arrayMap stepTable) (arrayMap stepInverse) (by decide +kernel) (by decide +kernel)

private def representativeTables : Array (Array (Fin 5)) := #[
  ${vertexRepresentatives.map(leanArray).join(",\n  ")}]

private def representativeInverseTables : Array (Array (Fin 5)) := #[
  ${vertexRepresentatives.map(table => leanArray(inverse(table))).join(",\n  ")}]

private def repMap (i : Fin 30) : Fin 5 → Fin 5 :=
  arrayMap (representativeTables[i.val]?.getD #[])

private def repInverse (i : Fin 30) : Fin 5 → Fin 5 :=
  arrayMap (representativeInverseTables[i.val]?.getD #[])

private theorem repInvChecks :
    ∀ i : Fin 30, agrees (repInverse i ∘ repMap i) id = true ∧
      agrees (repMap i ∘ repInverse i) id = true := by decide +kernel

def representative (i : Fin 30) : Equiv.Perm (Fin 5) :=
  makePerm (repMap i) (repInverse i) (repInvChecks i).1 (repInvChecks i).2

def cosetMember (label : Fin 30 × Fin 2) : Equiv.Perm (Fin 5) :=
  if label.2 = 0 then representative label.1 else representative label.1 * involution

${programData}

private def program : Array (Row 30) := ${rowChunks.map((_, i) => chunkName(i)).join(" ++ ")}

private def selected : Array ℕ := ${leanArray(sharpRows)}

private def inverseAddress : Array (Array (Fin 30)) := #[
  ${inverseAddress.map(leanArray).join(",\n  ")}]
`;

const footer = `
theorem involution_square : involution * involution = 1 := by decide +kernel

theorem involution_ne_one : involution ≠ 1 := by decide +kernel

theorem step_even : step ∈ alternatingGroup (Fin 5) := by
  rw [Equiv.Perm.mem_alternatingGroup]
  decide +kernel

private theorem cosetEven : ∀ label, Equiv.Perm.sign (cosetMember label) = 1 := by
  decide +kernel

/-- Every element of A5 occurs exactly once among the two entries of the 30 cosets. -/
def enumeratedCosets (label : Fin 30 × Fin 2) : alternatingGroup (Fin 5) :=
  ⟨cosetMember label, Equiv.Perm.mem_alternatingGroup.mpr (cosetEven label)⟩

private theorem distinctCosetEntries :
    ∀ a b, cosetMember a = cosetMember b → a = b := by decide +kernel

theorem cosets_bijective : Function.Bijective enumeratedCosets := by
  refine (Fintype.bijective_iff_injective_and_card enumeratedCosets).mpr ⟨?_, ?_⟩
  · intro a b hab
    exact distinctCosetEntries a b (congrArg Subtype.val hab)
  · rw [card_alternatingGroup, Fintype.card_prod]
    norm_num

/-- The two possible arcs from a coset of the order-two subgroup are gsH and ghsH. -/
def edge (v u : Fin 30) : Prop :=
  ∃ i j : Fin 2, cosetMember (v, i) * step = cosetMember (u, j)

instance (v u : Fin 30) : Decidable (edge v u) := by
  unfold edge
  infer_instance

private theorem edgesChecked :
    ∀ v u : Fin 30, edge v u ↔ factors 0 v = u ∨ factors 1 v = u := by
  decide +kernel

private theorem factorsDisjoint : ∀ v : Fin 30, factors 0 v ≠ factors 1 v := by
  decide +kernel

private theorem factorsLoopless : ∀ (i : Fin 2) (v : Fin 30), factors i v ≠ v := by
  decide +kernel

theorem factorization :
    (∀ v i, edge v (factors i v)) ∧
      (∀ v u, edge v u → ∃! i, factors i v = u) := by
  constructor
  · intro v i
    apply (edgesChecked v (factors i v)).mpr
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro v u hvu
    rcases (edgesChecked v u).mp hvu with hp | hp
    · refine ⟨0, hp, ?_⟩
      intro i hi
      fin_cases i
      · rfl
      · exact False.elim (factorsDisjoint v (hp.trans hi.symm))
    · refine ⟨1, hp, ?_⟩
      intro i hi
      fin_cases i
      · exact False.elim (factorsDisjoint v (hi.trans hp.symm))
      · rfl

private theorem programVerifies : programOK factors program = true := by decide +kernel

private theorem sharpVerifies : sharpOK program selected inverseAddress = true := by
  decide +kernel

private theorem outputBounds :
    ∀ j : Fin 30, outputRow selected j < program.size := by decide +kernel

private def letterIndex (i : Fin 2) : Fin 30 :=
  if i = 0 then 1 else 2

private theorem outputOne :
    ∀ v : Fin 30, rowMap program (outputRow selected (0 : Fin 30)) v = v := by
  decide +kernel

private theorem outputLetters :
    ∀ (i : Fin 2) (v : Fin 30),
      rowMap program (outputRow selected (letterIndex i)) v = factors i v := by
  decide +kernel

theorem sharply_transitive_permutations :
    ∃ P : Fin 30 → Equiv.Perm (Fin 30),
      (∀ j, P j ∈ Subgroup.closure (Set.range factors)) ∧
      (P 0 = 1) ∧ (∀ i, P (letterIndex i) = factors i) ∧
      ∀ v u : Fin 30, ∃! j, P j v = u := by
  obtain ⟨P, hp, hmap, hsharp⟩ :=
    checked_family factors program selected inverseAddress programVerifies sharpVerifies outputBounds
  refine ⟨P, hp, ?_, ?_, hsharp⟩
  · exact Equiv.ext fun v => (hmap 0 v).trans (outputOne v)
  · intro i
    exact Equiv.ext fun v => (hmap (letterIndex i) v).trans (outputLetters i v)

theorem prescribed_spanning_words :
    ∃ W : Finset (List (Fin 2)), [] ∈ W ∧ (∀ i, [i] ∈ W) ∧
      ∀ v u : Fin 30, ∃! w, w ∈ W ∧ endpoint factors w v = u := by
  obtain ⟨P, hp, hone, hletters, hsharp⟩ := sharply_transitive_permutations
  have hnonid (i : Fin 2) : factors i ≠ 1 := by
    intro hi
    exact factorsLoopless i 0 (by rw [hi]; rfl)
  have hdiff : Function.Injective factors := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (factorsDisjoint 0 (congrArg (fun p : Equiv.Perm (Fin 30) => p 0) hij))
    · exact False.elim (factorsDisjoint 0 (congrArg (fun p : Equiv.Perm (Fin 30) => p 0) hij.symm))
    · rfl
  exact OMA.R_arxiv_2509_13432_R1_H2_R1.words_of_sharp_family
    factors P hp hsharp ⟨0, hone⟩ (fun i => ⟨letterIndex i, hletters i⟩) hnonid hdiff

end FaberA5Second
`;

writeFileSync(new URL("A5Second.lean", import.meta.url), header + footer);
