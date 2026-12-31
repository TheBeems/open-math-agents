import OMAReductions.R_arxiv_2509_13432_R2

/-! The 24 directed edges of the cube refute the fixed-factor assertion.
The graph consists of non-returning continuations of a directed edge.
Each vertex is numbered 8k + v, with cube vertex v and matching index k.
The matchings in order are
  [2,3,0,1,6,7,4,5], [4,5,3,2,0,1,7,6], [1,0,6,7,5,4,2,3].
The two factors cross the indicated edge and rotate k by one or two.
The three tested source-target pairs are (0, 3), (8, 11), (16, 19).
-/

namespace FaberCube
open OMA.S_arxiv_2509_13432

private abbrev Vertex := Fin 24
private abbrev Word := List (Fin 2)
private abbrev State := Fin 96

private def entry {α : Type} (a : Array α) (fallback : α) (i : Nat) : α :=
  a[i]?.getD fallback

/-- Each row is stored with its v-th image in the v-th base-32 digit. -/
private def atVertex (row : Nat) (v : Vertex) : Vertex :=
  ⟨((row >>> (5 * v.val)) % 32) % 24, Nat.mod_lt _ (by decide)⟩

private def forwardFactor (i : Fin 2) : Vertex → Vertex :=
  atVertex (if i = 0 then 127380155292210529281449982114963818 else 470406734848672231331763910190088818)

private def inverseFactor (i : Fin 2) : Vertex → Vertex :=
  atVertex (if i = 0 then 601383996228840990395061189683698193 else 213175770571276226276194960221220268)

private theorem factorInverses : ∀ (i : Fin 2) (v : Vertex),
    inverseFactor i (forwardFactor i v) = v ∧
      forwardFactor i (inverseFactor i v) = v := by
  decide +kernel

private def factors (i : Fin 2) : Equiv.Perm Vertex where
  toFun := forwardFactor i
  invFun := inverseFactor i
  left_inv v := (factorInverses i v).1
  right_inv v := (factorInverses i v).2

/-- All 96 rows of the closure. Row zero is the identity. -/
private def actionRows : Array Nat := #[
  984818244535754528103549039458486304, 127380155292210529281449982114963818, 470406734848672231331763910190088818,
  384817419998053276175060105330086483, 727843999555450920795396559974076483, 773025645656553982863949078045132006,
  86972486542694636193298695326017006, 899228929685020979357821649766454471, 213175770571161632687171267047339471,
  1383171692190274625618475298044169, 344409751248651976675932403373169169, 258357416672186664098192122257419692,
  601383996228648366148506050332544692, 344409751248730007333464066234144471, 687436330806127651953800520878134471,
  172768101821879456313321593920503181, 515794681378341158363635521995628181, 641791664978123166768910971152385782,
  984818244535520811389247425796375782, 429999066099270931832636033042439829, 773025645656668576452972487686429829,
  858821260935619679858694123000268832, 172768101821760333188043740281153832, 515794681378222035238357668356278832,
  984818244535561903856993616574749829, 298765085421702557186343233855634829, 858821260935853396572995419876003907,
  172768101821994049902345037156888907, 41790840441550481656999952881499533, 384817419998012183707313880956624533,
  601383996228840990395061189683698193, 944410575786238635015397644327688193, 687436330806168744421546995189091492,
  1383171692309397750896612469976492, 944410575786160604357865948212920418, 258357416672301257687215565493805418,
  127380155292169436813703757741501868, 470406734848631138864017685816626868, 813433314406028783484354140460616868,
  258357416672420380812493419133154767, 601383996228882082862807347208279767, 213175770571354256933726689931075946,
  556202350127815958984040618006200946, 944410575786046010768842504976534692, 687436330806049621296268858017159169,
  127380155292091406156171778094151119, 470406734848553108206485706169276119, 556202350127857051451786808784574993,
  899228929685254696072123263428564993, 213175770571395349401472880709449993, 601383996228762959737529493568930418,
  470406734848438514617462329781770769, 813433314405836159237798784425760769, 899228929685135572946845342940335268,
  213175770571276226276194960221220268, 298765085421895181432898656739371304, 86972486542575513068020558154084683,
  429999066099037215118334486229209683, 41790840441784198371301533289817582, 384817419998245900421615461364942582,
  429999066099078307586080960540166704, 773025645656475952206417415184156704, 86972486542616605535767032465041704,
  515794681378455751952658965232013907, 384817419998131306832592084977437232, 727843999555528951452928539621427232,
  86972486542809229782322104967314829, 298765085421661464718597043077260782, 515794681378263127706103825880860406,
  858821260935660772326440280524850406, 984818244535639934514525346284605507, 298765085421780587843874963565490507,
  641791664978242289894188891640615507, 727843999555643545041951916008932582, 429999066099156338243612623401142006,
  41790840441591574124746177254961483, 773025645656434859738670940873199683, 41790840441669604782278156902312232,
  641791664978164259236657161930759829, 172768101821801425655789897805735406, 641791664978356883483212584814496304,
  556202350127737928326508888296345268, 344409751248537383086908993731871346, 687436330805935027707245448375861346,
  813433314405950752826822160813266119, 899228929685213603604377072650190946, 127380155291976812567148401706645769,
  344409751248771099801210540545101492, 1383171692268305283150138159019471, 1383171692075681036595065656746346,
  556202350127623334737485195122464471, 944410575786279727483143801852269767, 813433314406069875952100364834078818,
  258357416672379288344747261608573193, 727843999555409828327650335600614533, 858821260935738802983971976639618181]

/-- Successor rows under left composition with each of the two factors. -/
private def successorRows : Array (State × State) := #[
  (1, 2), (3, 4), (5, 6), (7, 8), (9, 10), (11, 12), (13, 14), (15, 16),
  (17, 18), (19, 20), (21, 22), (23, 21), (24, 25), (26, 27), (28, 29), (30, 31),
  (32, 33), (34, 35), (36, 37), (38, 36), (39, 40), (41, 42), (12, 43), (44, 9),
  (45, 46), (47, 48), (49, 47), (50, 34), (51, 52), (53, 54), (0, 55), (56, 57),
  (58, 59), (60, 61), (62, 60), (63, 26), (64, 65), (20, 66), (67, 17), (68, 69),
  (70, 71), (72, 70), (73, 58), (6, 74), (75, 3), (59, 73), (76, 56), (65, 77),
  (27, 63), (78, 24), (18, 67), (61, 62), (71, 72), (79, 68), (80, 0), (81, 53),
  (82, 83), (84, 45), (46, 84), (85, 41), (52, 86), (35, 50), (87, 32), (14, 88),
  (48, 49), (89, 82), (10, 44), (90, 7), (83, 89), (54, 81), (86, 51), (42, 85),
  (91, 39), (33, 87), (92, 1), (2, 92), (93, 30), (37, 38), (43, 11), (40, 91),
  (31, 93), (94, 28), (69, 79), (77, 64), (25, 78), (22, 23), (29, 94), (95, 15),
  (74, 5), (57, 76), (4, 75), (66, 19), (55, 80), (16, 95), (88, 13), (8, 90)]

private def act (s : State) : Vertex → Vertex :=
  atVertex (entry actionRows 0 s.val)

private def nextState (i : Fin 2) (s : State) : State :=
  let pair := entry successorRows (0, 0) s.val
  if i = 0 then pair.1 else pair.2

private theorem identityRow : ∀ v : Vertex, act 0 v = v := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem successorCorrect : ∀ (s : State) (i : Fin 2) (v : Vertex),
    act (nextState i s) v = factors i (act s v) := by
  decide +kernel

private def wordState (w : Word) : State := w.foldr nextState 0

private theorem wordAction (w : Word) (v : Vertex) :
    act (wordState w) v = endpoint factors w v := by
  induction w with
  | nil => exact identityRow v
  | cons i w ih =>
    change act (nextState i (wordState w)) v = factors i (endpoint factors w v)
    rw [successorCorrect, ih]

/-- Every fixed-point-free row hits zero or two of the three named pairs. -/
private abbrev zeroOrTwo (a b c : Prop) : Prop :=
  (a → b ∨ c) ∧ (b → a ∨ c) ∧ (c → a ∨ b) ∧ ¬(a ∧ b ∧ c)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem parityRows : ∀ s : State, (∀ v : Vertex, act s v ≠ v) →
    zeroOrTwo (act s 0 = 3) (act s 8 = 11) (act s 16 = 19) := by
  decide +kernel

private theorem parityWord (w : Word) (h : ∀ v : Vertex, endpoint factors w v ≠ v) :
    zeroOrTwo (endpoint factors w 0 = 3) (endpoint factors w 8 = 11)
      (endpoint factors w 16 = 19) := by
  have fixedPointFree (v : Vertex) : act (wordState w) v ≠ v := by
    rw [wordAction]
    exact h v
  simpa only [wordAction] using parityRows (wordState w) fixedPointFree

private theorem noSharpWords (W : Finset Word) (empty : [] ∈ W)
    (sharp : ∀ v u : Vertex, ∃! w, w ∈ W ∧ endpoint factors w v = u) : False := by
  have noFixedPoint (w : Word) (hw : w ∈ W) (hne : w ≠ [])
      (v : Vertex) : endpoint factors w v ≠ v := by
    intro hv
    obtain ⟨z, _, unique⟩ := sharp v v
    exact hne ((unique w ⟨hw, hv⟩).trans (unique [] ⟨empty, rfl⟩).symm)
  obtain ⟨a, ha, ua⟩ := sharp 0 3
  obtain ⟨b, hb, ub⟩ := sharp 8 11
  obtain ⟨c, hc, uc⟩ := sharp 16 19
  have an : a ≠ [] := by
    rintro rfl
    exact (by decide : (0 : Vertex) ≠ 3) ha.2
  have bn : b ≠ [] := by
    rintro rfl
    exact (by decide : (8 : Vertex) ≠ 11) hb.2
  have cn : c ≠ [] := by
    rintro rfl
    exact (by decide : (16 : Vertex) ≠ 19) hc.2
  have ap := parityWord a (noFixedPoint a ha.1 an)
  have bp := parityWord b (noFixedPoint b hb.1 bn)
  have cp := parityWord c (noFixedPoint c hc.1 cn)
  rcases ap.1 ha.2 with hab | hac
  · have ab : a = b := ub a ⟨ha.1, hab⟩
    have ca : c = a := by
      rcases cp.2.2.1 hc.2 with hca | hcb
      · exact ua c ⟨hc.1, hca⟩
      · exact (ub c ⟨hc.1, hcb⟩).trans ab.symm
    exact ap.2.2.2 ⟨ha.2, hab, by simpa only [ca] using hc.2⟩
  · have ac : a = c := uc a ⟨ha.1, hac⟩
    have ba : b = a := by
      rcases bp.2.1 hb.2 with hba | hbc
      · exact ua b ⟨hb.1, hba⟩
      · exact (uc b ⟨hb.1, hbc⟩).trans ac.symm
    exact ap.2.2.2 ⟨ha.2, by simpa only [ba] using hb.2, hac⟩

private abbrev edge (v u : Vertex) : Prop :=
  factors 0 v = u ∨ factors 1 v = u

private theorem edgeIrrefl : ∀ v : Vertex, ¬ edge v v := by
  decide +kernel

private theorem distinctFactors : ∀ v : Vertex, factors 0 v ≠ factors 1 v := by
  decide +kernel

private theorem factorEdge (v : Vertex) (i : Fin 2) : edge v (factors i v) := by
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem factorsExhaust (v u : Vertex) (h : edge v u) :
    ∃! i : Fin 2, factors i v = u := by
  rcases h with huv | huv
  · refine ⟨0, huv, ?_⟩
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj' with rfl | rfl
    · rfl
    · exact (distinctFactors v (huv.trans hj.symm)).elim
  · refine ⟨1, huv, ?_⟩
    intro j hj
    have hj' : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rcases hj' with rfl | rfl
    · exact (distinctFactors v (hj.trans huv.symm)).elim
    · rfl

private theorem degreeTwo (v : Vertex) : {u | edge v u}.ncard = 2 := by
  have h : {u | edge v u} = ({factors 0 v, factors 1 v} : Set Vertex) := by
    ext u
    simp [edge, eq_comm]
  rw [h]
  exact Set.ncard_pair (distinctFactors v)

/-- The cube translations and cyclic permutations of the three coordinate axes.
Each row sends dart zero to the dart indexed by that row. -/
private def automorphismRows : Array Nat := #[
  984818244535754528103549039458486304, 944538608299847986500403370965142529, 556202350128439920697388969052110946,
  515922713892533379094243300558767171, 813305281892382493809562908486768804, 773025645656475952206417239993425029,
  384689387485067886403402838080393446, 344409751249161344800257169587049671, 650458723073289717868920875060507208,
  607580482412446709295424342317577833, 209487149477051537379849816045497802, 166692492051781075130263832641350123,
  479280093372207868870576941443916492, 436401852711364860297080408700987117, 48368604533425370967267142072122702,
  5573947108154908717681158667975023, 295578290238353066601207446488401552, 252783632813082604351621463084253873,
  891822162839765976330634040301738258, 848943922178922967757137507558808883, 134459745294726900188624772515026452,
  91665087869456437939038789110878773, 720643533138684127332290106685147542, 677765292477841118758793573942218167]

private def inverseAutomorphismRows : Array Vertex := #[
  0, 1, 2, 3, 4, 5, 6, 7, 16, 20, 12, 22,
  10, 14, 13, 23, 8, 18, 17, 21, 9, 19, 11, 15]

private def shift (k : Vertex) : Vertex → Vertex :=
  atVertex (entry automorphismRows 0 k.val)

private def inverseShift (k : Vertex) : Vertex → Vertex :=
  shift (entry inverseAutomorphismRows 0 k.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem shiftInverses : ∀ (k v : Vertex),
    inverseShift k (shift k v) = v ∧ shift k (inverseShift k v) = v := by
  decide +kernel

private def shiftPerm (k : Vertex) : Equiv.Perm Vertex where
  toFun := shift k
  invFun := inverseShift k
  left_inv v := (shiftInverses k v).1
  right_inv v := (shiftInverses k v).2

private theorem shiftZero : ∀ k : Vertex, shiftPerm k 0 = k := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem shiftsSendArcs : ∀ (k v : Vertex) (i : Fin 2),
    edge (shift k v) (shift k (factors i v)) := by
  decide +kernel

private theorem shiftSendsEdge (k u v : Vertex) (h : edge u v) :
    edge (shift k u) (shift k v) := by
  rcases h with rfl | rfl
  · exact shiftsSendArcs k u 0
  · exact shiftsSendArcs k u 1

private theorem shiftsPreserve (k u v : Vertex) :
    edge (shiftPerm k u) (shiftPerm k v) ↔ edge u v := by
  constructor
  · intro h
    change edge (shift k u) (shift k v) at h
    have h' := shiftSendsEdge (entry inverseAutomorphismRows 0 k.val) _ _ h
    change edge (inverseShift k (shift k u)) (inverseShift k (shift k v)) at h'
    rw [(shiftInverses k u).1, (shiftInverses k v).1] at h'
    exact h'
  · exact shiftSendsEdge k u v

private theorem transitiveGraph : vertexTransitive edge := by
  intro x y
  refine ⟨(shiftPerm x).symm.trans (shiftPerm y), ?_, ?_⟩
  · change shiftPerm y ((shiftPerm x).symm x) = y
    have h := (shiftPerm x).symm_apply_apply (0 : Vertex)
    rw [shiftZero] at h
    rw [h, shiftZero]
  · intro u v
    change edge (shiftPerm y ((shiftPerm x).symm u)) (shiftPerm y ((shiftPerm x).symm v))
      ↔ edge u v
    have hy := shiftsPreserve y ((shiftPerm x).symm u) ((shiftPerm x).symm v)
    have hx := shiftsPreserve x ((shiftPerm x).symm u) ((shiftPerm x).symm v)
    exact hy.trans (by simpa only [Equiv.apply_symm_apply] using hx.symm)

private theorem wordWalk (w : Word) (v : Vertex) :
    Relation.ReflTransGen edge v (endpoint factors w v) := by
  induction w with
  | nil => exact .refl
  | cons i w ih =>
    exact .tail ih (factorEdge (endpoint factors w v) i)

private theorem shiftWalk (k : Vertex) {u v : Vertex} (h : Relation.ReflTransGen edge u v) :
    Relation.ReflTransGen edge (shiftPerm k u) (shiftPerm k v) := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .tail ih ((shiftsPreserve k _ _).mpr h)

/-- A positive word from dart zero to each dart, in the registered foldr order. -/
private def pathsFromZero : Array Word := #[
  [], [1, 0, 0, 0, 0], [0, 0, 1, 0, 0], [1, 0], [0, 1, 0, 0, 0],
  [1, 0, 1, 0], [0, 1], [0, 0, 0], [1, 1, 1, 0], [0, 1, 0],
  [0], [1, 0, 1, 1], [0, 0, 1], [0, 0, 0, 0], [1, 1],
  [1, 0, 0], [0, 0, 0, 1], [1, 1, 0], [1], [0, 0],
  [1, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0], [0, 1, 1]]

private def pathTo (v : Vertex) : Word := entry pathsFromZero [] v.val

set_option maxHeartbeats 0 in
private theorem pathEndpoint : ∀ v : Vertex, endpoint factors (pathTo v) 0 = v := by
  decide +kernel

private theorem stronglyConnected (x y : Vertex) : Relation.ReflTransGen edge x y := by
  let v := (shiftPerm x).symm y
  have h := wordWalk (pathTo v) (0 : Vertex)
  rw [pathEndpoint] at h
  have hx := shiftWalk x h
  simpa only [shiftZero, v, Equiv.apply_symm_apply] using hx

theorem fixedFactorCounterexample : ¬ (OMA.R_arxiv_2509_13432_R2.H2) := by
  intro h
  obtain ⟨W, hEmpty, _, hSharp⟩ :=
    h 24 (by decide) edge edgeIrrefl stronglyConnected transitiveGraph degreeTwo
      factors factorEdge factorsExhaust
  exact noSharpWords W hEmpty hSharp

end FaberCube
