${
  $d r A $.
  $d r B $.
  $( Substitution of the source in the normalized family. $)
  rmexnormeq $p |- ( A = B -> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } = { r e. ( ( 0 ( ball ` (
    abs o. - ) ) 1 ) ^m B ) | ( ( r ` 0 ) = 0 /\ B C_ dom ( CC _D r ) ) } ) $=
    cA cB wceq cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa cc0 vr cv
      cfv cc0 wceq cB cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co cc0 c1 cabs cmin ccom cbl cfv co cB cmap co cA cB wceq
      cA cB cc0 c1 cabs cmin ccom cbl cfv co cmap cA cB wceq id oveq2d cA cB
      wceq cA cc vr cv cdv co cdm wss cB cc vr cv cdv co cdm wss cc0 vr cv cfv
      cc0 wceq cA cB cc vr cv cdv co cdm sseq1 anbi2d rabeqbidv $.
$}
${
  $d A w $.
  $d w x $.
  rmjointcut265.1 $e |- ( x = A -> ( z : NN --> { y e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m B ) | ( ( y ` 0 ) = 0 /\ B C_ dom ( CC _D y ) ) } <-> .|| :
    NN --> { y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m C ) | ( ( y ` 0 ) = 0
    /\ C C_ dom ( CC _D y ) ) } ) ) $.
  rmjointcut265.2 $e |- ( x = A -> ( E. e e. { y e. ( ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ^m B ) | ( ( y ` 0 ) = 0 /\ B C_ dom ( CC _D y ) ) } ( ( w : NN
    --> NN /\ A. v e. NN ( w ` ( v + 1 ) ) e. ( ZZ>= ` ( ( w ` v ) + 1 ) ) )
    /\ A. u e. ~P B ( ( ( TopOpen ` CCfld ) |`t u ) e. Comp -> ( t e. NN |-> (
    ( ( z o. w ) ` t ) |` u ) ) ( ~~>u ` u ) ( e |` u ) ) ) <-> E. e e. { y e.
    ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m C ) | ( ( y ` 0 ) = 0 /\ C C_ dom (
    CC _D y ) ) } ( ( w : NN --> NN /\ A. v e. NN ( w ` ( v + 1 ) ) e. ( ZZ>=
    ` ( ( w ` v ) + 1 ) ) ) /\ A. u e. ~P C ( ( ( TopOpen ` CCfld ) |`t u ) e.
    Comp -> ( t e. NN |-> ( ( ( .|| o. w ) ` t ) |` u ) ) ( ~~>u ` u ) ( e |`
    u ) ) ) ) ) $.
  $( Shared derivation using imbi12d, exbidv. $)
  rmjointcut265 $p |- ( x = A -> ( ( z : NN --> { y e. ( ( 0 ( ball ` ( abs o.
    - ) ) 1 ) ^m B ) | ( ( y ` 0 ) = 0 /\ B C_ dom ( CC _D y ) ) } -> E. w E.
    e e. { y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m B ) | ( ( y ` 0 ) = 0 /\
    B C_ dom ( CC _D y ) ) } ( ( w : NN --> NN /\ A. v e. NN ( w ` ( v + 1 ) )
    e. ( ZZ>= ` ( ( w ` v ) + 1 ) ) ) /\ A. u e. ~P B ( ( ( TopOpen ` CCfld )
    |`t u ) e. Comp -> ( t e. NN |-> ( ( ( z o. w ) ` t ) |` u ) ) ( ~~>u ` u
    ) ( e |` u ) ) ) ) <-> ( .|| : NN --> { y e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m C ) | ( ( y ` 0 ) = 0 /\ C C_ dom ( CC _D y ) ) } -> E. w E. e e. {
    y e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m C ) | ( ( y ` 0 ) = 0 /\ C C_
    dom ( CC _D y ) ) } ( ( w : NN --> NN /\ A. v e. NN ( w ` ( v + 1 ) ) e. (
    ZZ>= ` ( ( w ` v ) + 1 ) ) ) /\ A. u e. ~P C ( ( ( TopOpen ` CCfld ) |`t u
    ) e. Comp -> ( t e. NN |-> ( ( ( .|| o. w ) ` t ) |` u ) ) ( ~~>u ` u ) (
    e |` u ) ) ) ) ) ) $=
    vx cv cA wceq cn cc0 vy cv cfv cc0 wceq cB cc vy cv cdv co cdm wss wa vy
      cc0 c1 cabs cmin ccom cbl cfv co cB cmap co crab vz cv wf cn cc0 vy cv
      cfv cc0 wceq cC cc vy cv cdv co cdm wss wa vy cc0 c1 cabs cmin ccom cbl
      cfv co cC cmap co crab c.pa wf cn cn vw cv wf vv cv c1 caddc co vw cv
      cfv vv cv vw cv cfv c1 caddc co cuz cfv wcel vv cn wral wa ccnfld ctopn
      cfv vu cv crest co ccmp wcel vt cn vt cv vz cv vw cv ccom cfv vu cv cres
      cmpt ve cv vu cv cres vu cv culm cfv wbr wi vu cB cpw wral wa ve cc0 vy
      cv cfv cc0 wceq cB cc vy cv cdv co cdm wss wa vy cc0 c1 cabs cmin ccom
      cbl cfv co cB cmap co crab wrex vw wex cn cn vw cv wf vv cv c1 caddc co
      vw cv cfv vv cv vw cv cfv c1 caddc co cuz cfv wcel vv cn wral wa ccnfld
      ctopn cfv vu cv crest co ccmp wcel vt cn vt cv c.pa vw cv ccom cfv vu cv
      cres cmpt ve cv vu cv cres vu cv culm cfv wbr wi vu cC cpw wral wa ve
      cc0 vy cv cfv cc0 wceq cC cc vy cv cdv co cdm wss wa vy cc0 c1 cabs cmin
      ccom cbl cfv co cC cmap co crab wrex vw wex rmjointcut265.1 vx cv cA
      wceq cn cn vw cv wf vv cv c1 caddc co vw cv cfv vv cv vw cv cfv c1 caddc
      co cuz cfv wcel vv cn wral wa ccnfld ctopn cfv vu cv crest co ccmp wcel
      vt cn vt cv vz cv vw cv ccom cfv vu cv cres cmpt ve cv vu cv cres vu cv
      culm cfv wbr wi vu cB cpw wral wa ve cc0 vy cv cfv cc0 wceq cB cc vy cv
      cdv co cdm wss wa vy cc0 c1 cabs cmin ccom cbl cfv co cB cmap co crab
      wrex cn cn vw cv wf vv cv c1 caddc co vw cv cfv vv cv vw cv cfv c1 caddc
      co cuz cfv wcel vv cn wral wa ccnfld ctopn cfv vu cv crest co ccmp wcel
      vt cn vt cv c.pa vw cv ccom cfv vu cv cres cmpt ve cv vu cv cres vu cv
      culm cfv wbr wi vu cC cpw wral wa ve cc0 vy cv cfv cc0 wceq cC cc vy cv
      cdv co cdm wss wa vy cc0 c1 cabs cmin ccom cbl cfv co cC cmap co crab
      wrex vw rmjointcut265.2 exbidv imbi12d $.
$}


${
  $d a r i b k s $.
  $d a A $.
  $d r A $.
  $d i A $.
  $d b A $.
  $d k A $.
  $d s A $.
  $( Substitute an open source into the one-family compactness statement. $)
  rmexmontdom $p |- ( a = A -> ( ( ( a C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0
    e. a /\ ( ( TopOpen ` CCfld ) |`t a ) e. SConn ) -> A. i ( i : NN --> { r
    e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m a ) | ( ( r ` 0 ) = 0 /\ a C_ dom
    ( CC _D r ) ) } -> E. k E. s e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    ^m a ) | ( ( r ` 0 ) = 0 /\ a C_ dom ( CC _D r ) ) } ( ( k : NN --> NN /\
    A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. b e.
    ~P a ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( i o. k
    ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) ) <-> ( ( A C_ ( 0 ( ball `
    ( abs o. - ) ) 1 ) /\ 0 e. A /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn )
    -> A. i ( i : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( (
    r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } -> E. k E. s e. { r e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r )
    ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k `
    n ) + 1 ) ) ) /\ A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> (
    m e. NN |-> ( ( ( i o. k ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) )
    ) ) $=
    va cv cA wceq va cv cc0 c1 cabs cmin ccom cbl cfv co wss cc0 va cv wcel
      ccnfld ctopn cfv va cv crest co csconn wcel w3a cA cc0 c1 cabs cmin ccom
      cbl cfv co wss cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a
      cn cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co va cv cmap co crab vi cv wf cn cn vk cv wf vn
      cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb va
      cv cpw wral wa vs cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co va cv cmap co crab wrex vk wex wi
      vi wal cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co cA cmap co crab vi cv wf cn cn vk cv wf vn cv
      c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA
      cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wrex vk wex wi vi wal
      va cv cA wceq va cv cc0 c1 cabs cmin ccom cbl cfv co wss cA cc0 c1 cabs
      cmin ccom cbl cfv co wss cc0 va cv wcel cc0 cA wcel ccnfld ctopn cfv va
      cv crest co csconn wcel ccnfld ctopn cfv cA crest co csconn wcel va cv
      cA cc0 c1 cabs cmin ccom cbl cfv co sseq1 va cv cA cc0 eleq2 va cA
      ccnfld ctopn cfv va cv crest ccnfld ctopn cfv cA csconn va cv cA ccnfld
      ctopn cfv crest oveq2 rmws375 3anbi123d va cv cA wceq cn cc0 vr cv cfv
      cc0 wceq va cv cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co va cv cmap co crab vi cv wf cn cn vk cv wf vn cv c1 caddc co vk
      cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld
      ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb va cv cpw wral wa
      vs cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co va cv cmap co crab wrex vk wex wi cn cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cA cmap co crab vi cv wf cn cn vk cv wf vn cv c1 caddc co vk cv
      cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn
      cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres
      cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa vs cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab wrex vk wex wi vi va vr vi vk vn vb vm cA va
      cv cA vi cv vs va cv cA wceq cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co va cv cmap co crab cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab vi cv cn va cv cA vr rmexnormeq feq3d va
      cv cA wceq cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp
      wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres
      vb cv culm cfv wbr wi vb va cv cpw wral wa cn cn vk cv wf vn cv c1 caddc
      co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom
      cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw
      wral wa vs cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co va cv cmap co crab cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab va cv cA vr rmexnormeq va cv cA wceq ccnfld ctopn cfv vb
      cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt
      vs cv vb cv cres vb cv culm cfv wbr wi vb va cv cpw wral ccnfld ctopn
      cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres
      cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral cn cn vk cv
      wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel
      vn cn wral wa va cv cA wceq va cv cpw cA cpw wceq ccnfld ctopn cfv vb cv
      crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs
      cv vb cv cres vb cv culm cfv wbr wi vb va cv cpw wral ccnfld ctopn cfv
      vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres
      cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wb va cv cA
      pweq ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv
      ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb va cv
      cpw cA cpw raleq syl anbi2d rexeqbidv rmjointcut265 albidv imbi12d $.
$}

${
  $d i b m s k r $.
  $d i A $.
  $d i H $.
  $d b A $.
  $d b H $.
  $d m A $.
  $d m H $.
  $d s A $.
  $d s H $.
  $d k A $.
  $d k H $.
  $d r A $.
  $d r H $.
  $( Substitute the chosen sequence of holomorphic maps. $)
  rmexmontseq $p |- ( i = H -> ( ( i : NN --> { r e. ( ( 0 ( ball ` ( abs o. -
    ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } -> E. k E. s
    e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A
    C_ dom ( CC _D r ) ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) )
    e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. b e. ~P A ( ( ( TopOpen ` CCfld )
    |`t b ) e. Comp -> ( m e. NN |-> ( ( ( i o. k ) ` m ) |` b ) ) ( ~~>u ` b
    ) ( s |` b ) ) ) ) <-> ( H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } -> E. k E. s e. { r
    e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom
    ( CC _D r ) ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. (
    ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b
    ) e. Comp -> ( m e. NN |-> ( ( ( H o. k ) ` m ) |` b ) ) ( ~~>u ` b ) ( s
    |` b ) ) ) ) ) ) $=
    vi vr vi vk vn vb vm cH cA cA cH vs cn cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vi
      cv cH feq1 vi cv cH wceq cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn
      cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb
      cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt
      vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa cn cn vk cv wf
      vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn
      cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cH vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA
      cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vi cv cH wceq ccnfld
      ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cH vk cv ccom cfv
      vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral cn
      cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz
      cfv wcel vn cn wral wa vi cv cH wceq vi cv vk cv ccom cH vk cv ccom wceq
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom
      cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw
      wral ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cH vk cv ccom
      cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw
      wral wb vi cv cH vk cv coeq1 cA vs cv vm vi cv vk cv ccom cH vk cv ccom
      vb rmexequl syl anbi2d rexbidv rmjointcut265 $.
$}

${
  $d a i b m s k r n j $.
  $d a A $.
  $d a H $.
  $d i A $.
  $d i H $.
  $d b A $.
  $d b H $.
  $d m A $.
  $d m H $.
  $d s A $.
  $d s H $.
  $d k A $.
  $d k H $.
  $d r A $.
  $d r H $.
  $d n A $.
  $d n H $.
  $d j A $.
  $d j H $.
  rmexmontel.1 $e |- ( ph -> A. a e. ( TopOpen ` CCfld ) ( ( a C_ ( 0 ( ball `
    ( abs o. - ) ) 1 ) /\ 0 e. a /\ ( ( TopOpen ` CCfld ) |`t a ) e. SConn )
    -> A. i ( i : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m a ) | ( (
    r ` 0 ) = 0 /\ a C_ dom ( CC _D r ) ) } -> E. k E. s e. { r e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) ^m a ) | ( ( r ` 0 ) = 0 /\ a C_ dom ( CC _D r )
    ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k `
    n ) + 1 ) ) ) /\ A. b e. ~P a ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> (
    m e. NN |-> ( ( ( i o. k ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) )
    ) $.
  rmexmontel.2 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmexmontel.3 $e |- ( ph -> ( A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. A
    /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) $.
  rmexmontel.4 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  $( Use the universal compactness premise for a single sequence. Convergence
    at each point follows by the compactness of its singleton. $)
  rmexmontel $p |- ( ph -> E. k E. s e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ( ( k : NN --> NN
    /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. j
    e. A ( n e. NN |-> ( ( ( H o. k ) ` n ) ` j ) ) ~~> ( s ` j ) /\ A. b e.
    ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( H o. k
    ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) $=
    wph cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv cH vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm
      cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wrex
      vk wex cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral wa vn cn vj cv vn cv cH vk cv ccom cfv
      cfv cmpt vj cv vs cv cfv cli wbr vj cA wral ccnfld ctopn cfv vb cv crest
      co ccmp wcel vm cn vm cv cH vk cv ccom cfv vb cv cres cmpt vs cv vb cv
      cres vb cv culm cfv wbr wi vb cA cpw wral w3a vs cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab wrex vk wex wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cH wf
      cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv cH vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm
      cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wrex
      vk wex rmexmontel.4 wph cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vi cv wf cn
      cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz
      cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn
      vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm
      cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wrex
      vk wex wi vi wal cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab cH wf cn cn vk cv wf
      vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn
      cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cH vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA
      cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr
      cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wrex vk wex wi wph cA
      cc0 c1 cabs cmin ccom cbl cfv co wss cc0 cA wcel ccnfld ctopn cfv cA
      crest co csconn wcel w3a cn cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab vi cv wf
      cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv
      culm cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wrex vk wex wi vi wal rmexmontel.3 wph va cv cc0 c1 cabs cmin ccom cbl
      cfv co wss cc0 va cv wcel ccnfld ctopn cfv va cv crest co csconn wcel
      w3a cn cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss wa vr cc0 c1
      cabs cmin ccom cbl cfv co va cv cmap co crab vi cv wf cn cn vk cv wf vn
      cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb va
      cv cpw wral wa vs cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv co cdm wss
      wa vr cc0 c1 cabs cmin ccom cbl cfv co va cv cmap co crab wrex vk wex wi
      vi wal wi cA cc0 c1 cabs cmin ccom cbl cfv co wss cc0 cA wcel ccnfld
      ctopn cfv cA crest co csconn wcel w3a cn cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      vi cv wf cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp
      wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres
      vb cv culm cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab wrex vk wex wi vi wal wi va ccnfld ctopn cfv cA cA vi vk vm vn vs
      vr va vb rmexmontdom rmexmontel.1 rmexmontel.2 rspcdva mpd wph cn cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom
      cbl cfv co cA cmap co crab vi cv wf cn cn vk cv wf vn cv c1 caddc co vk
      cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld
      ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cv vk cv ccom cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa vs
      cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab wrex vk wex wi cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab cH wf cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk
      cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel vm cn vm cv cH vk cv ccom cfv vb cv cres cmpt vs cv
      vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co
      cA cmap co crab wrex vk wex wi vi cH cvv wph cn cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab cvv cH rmexmontel.4 cn cvv wcel wph nnex a1i fexd cA vi vk
      vm vn cH vs vr vb rmexmontseq spcdvw mpd mpd cA vj vk vm vn cH vs vr vb
      rmbllimsingle syl $.
$}

${
  $( The unit disk itself satisfies the source conditions. $)
  rmexmontball $p |- ( ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) /\ 0 e. ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ ( ( TopOpen `
    CCfld ) |`t ( 0 ( ball ` ( abs o. - ) ) 1 ) ) e. SConn ) $=
    cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv co wss cc0
      cc0 c1 cabs cmin ccom cbl cfv co wcel ccnfld ctopn cfv cc0 c1 cabs cmin
      ccom cbl cfv co crest co csconn wcel cc0 c1 cabs cmin ccom cbl cfv co
      ssid rmdkb0 cc0 cc wcel c1 cxr wcel wa ccnfld ctopn cfv cc0 c1 cabs cmin
      ccom cbl cfv co crest co csconn wcel cc0 cc wcel c1 cxr wcel 0cn 1xr
      pm3.2i cc0 c1 cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn cfv ccnfld
      ctopn cfv cc0 c1 cabs cmin ccom cbl cfv co crest co ccnfld ctopn cfv
      eqid cc0 c1 cabs cmin ccom cbl cfv co eqid ccnfld ctopn cfv cc0 c1 cabs
      cmin ccom cbl cfv co crest co eqid blsconn ax-mp 3pm3.2i $.
$}

${
  $d a i b m s k r n j w e $.
  $d a A $.
  $d a H $.
  $d a L $.
  $d i A $.
  $d i H $.
  $d i L $.
  $d b A $.
  $d b H $.
  $d b L $.
  $d m A $.
  $d m H $.
  $d m L $.
  $d s A $.
  $d s H $.
  $d s L $.
  $d k A $.
  $d k H $.
  $d k L $.
  $d r A $.
  $d r H $.
  $d r L $.
  $d n A $.
  $d n H $.
  $d n L $.
  $d j A $.
  $d j H $.
  $d j L $.
  $d w A $.
  $d w H $.
  $d w L $.
  $d e A $.
  $d e H $.
  $d e L $.
  $d e ph $.
  rmjointall.1 $e |- ( ph -> A. a e. ( TopOpen ` CCfld ) ( ( a C_ ( 0 ( ball `
    ( abs o. - ) ) 1 ) /\ 0 e. a /\ ( ( TopOpen ` CCfld ) |`t a ) e. SConn )
    -> A. i ( i : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m a ) | ( (
    r ` 0 ) = 0 /\ a C_ dom ( CC _D r ) ) } -> E. k E. s e. { r e. ( ( 0 (
    ball ` ( abs o. - ) ) 1 ) ^m a ) | ( ( r ` 0 ) = 0 /\ a C_ dom ( CC _D r )
    ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k `
    n ) + 1 ) ) ) /\ A. b e. ~P a ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> (
    m e. NN |-> ( ( ( i o. k ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) ) )
    ) $.
  rmjointall.2 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmjointall.3 $e |- ( ph -> ( A C_ ( 0 ( ball ` ( abs o. - ) ) 1 ) /\ 0 e. A
    /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) $.
  rmjointall.4 $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmjointall.5 $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` (
    abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  $( A single universal normal-family hypothesis suffices for simultaneous
    subsequence extraction on the source and on the whole disk. $)
  rmjointall $p |- ( ph -> E. k E. s e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } E. w e. { r e. ( (
    0 ( ball ` ( abs o. - ) ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r
    ` 0 ) = 0 /\ ( 0 ( ball ` ( abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ( ( k
    : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 )
    ) ) /\ A. j e. A ( n e. NN |-> ( ( ( H o. k ) ` n ) ` j ) ) ~~> ( s ` j )
    /\ A. b e. ~P ( 0 ( ball ` ( abs o. - ) ) 1 ) ( ( ( TopOpen ` CCfld ) |`t
    b ) e. Comp -> ( m e. NN |-> ( ( ( L o. k ) ` m ) |` b ) ) ( ~~>u ` b ) (
    w |` b ) ) ) ) $=
    wph vw cA ve vj vk vm vn cH cL vs vr vb rmjointall.4 rmjointall.5 wph cA
      vi vj vk vm vn cH vs vr va vb rmjointall.1 rmjointall.2 rmjointall.3
      rmjointall.4 rmexmontel wph cn cn ve cv wf vn cv c1 caddc co ve cv cfv
      vn cv ve cv cfv c1 caddc co cuz cfv wcel vn cn wral wa wa cc0 c1 cabs
      cmin ccom cbl cfv co vi vj vk vm vn cL ve cv ccom vs vr va vb wph va cv
      cc0 c1 cabs cmin ccom cbl cfv co wss cc0 va cv wcel ccnfld ctopn cfv va
      cv crest co csconn wcel w3a cn cc0 vr cv cfv cc0 wceq va cv cc vr cv cdv
      co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co va cv cmap co crab vi
      cv wf cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1
      caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp
      wcel vm cn vm cv vi cv vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres
      vb cv culm cfv wbr wi vb va cv cpw wral wa vs cc0 vr cv cfv cc0 wceq va
      cv cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co va cv
      cmap co crab wrex vk wex wi vi wal wi va ccnfld ctopn cfv wral cn cn ve
      cv wf vn cv c1 caddc co ve cv cfv vn cv ve cv cfv c1 caddc co cuz cfv
      wcel vn cn wral wa rmjointall.1 adantr wph cn cn ve cv wf vn cv c1 caddc
      co ve cv cfv vn cv ve cv cfv c1 caddc co cuz cfv wcel vn cn wral wa wa
      rmts206 cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv
      co wss cc0 cc0 c1 cabs cmin ccom cbl cfv co wcel ccnfld ctopn cfv cc0 c1
      cabs cmin ccom cbl cfv co crest co csconn wcel w3a wph cn cn ve cv wf vn
      cv c1 caddc co ve cv cfv vn cv ve cv cfv c1 caddc co cuz cfv wcel vn cn
      wral wa wa rmexmontball a1i wph cn cn ve cv wf vn cv c1 caddc co ve cv
      cfv vn cv ve cv cfv c1 caddc co cuz cfv wcel vn cn wral wa wa cn cn cc0
      vr cv cfv cc0 wceq cc0 c1 cabs cmin ccom cbl cfv co cc vr cv cdv co cdm
      wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cc0 c1 cabs cmin ccom cbl cfv
      co cmap co crab cL ve cv wph cn cc0 vr cv cfv cc0 wceq cc0 c1 cabs cmin
      ccom cbl cfv co cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl
      cfv co cc0 c1 cabs cmin ccom cbl cfv co cmap co crab cL wf cn cn ve cv
      wf vn cv c1 caddc co ve cv cfv vn cv ve cv cfv c1 caddc co cuz cfv wcel
      vn cn wral wa rmjointall.5 adantr wph cn cn ve cv wf vn cv c1 caddc co
      ve cv cfv vn cv ve cv cfv c1 caddc co cuz cfv wcel vn cn wral simprl
      fcod rmexmontel rmjoint $.
$}
