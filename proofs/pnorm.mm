
${
  $d A e $.
  $d A f $.
  $d A t $.
  $d A u $.
  $d A v $.
  $d A w $.
  $d A x $.
  $d A y $.
  $d A z $.
  $d B e $.
  $d B f $.
  $d B t $.
  $d B u $.
  $d B v $.
  $d B w $.
  $d B x $.
  $d B y $.
  $d B z $.
  $d e f $.
  $d e t $.
  $d e u $.
  $d e v $.
  $d e w $.
  $d e x $.
  $d e z $.
  $d f t $.
  $d f u $.
  $d f v $.
  $d f w $.
  $d f z $.
  $d ph x $.
  $d ph z $.
  $d t u $.
  $d t v $.
  $d t w $.
  $d t x $.
  $d t y $.
  $d t z $.
  $d u v $.
  $d u w $.
  $d u x $.
  $d u y $.
  $d u z $.
  $d v w $.
  $d v x $.
  $d v y $.
  $d v z $.
  $d w x $.
  $d w y $.
  $d w z $.
  $d x y $.
  $d y z $.
  rmwide221.1 $e |- ( ( ( ph /\ x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0 /\ A
    C_ dom ( CC _D y ) ) } ) /\ ps ) -> ( A e. ( TopOpen ` CCfld ) /\ 0 e. A
    /\ ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) ) $.
  rmwide221.2 $e |- ( ( ( ph /\ x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0 /\ A
    C_ dom ( CC _D y ) ) } ) /\ ps ) -> ( B e. { y e. ( CC ^m A ) | ( ( y ` 0
    ) = 0 /\ A C_ dom ( CC _D y ) ) } /\ A. v e. A ( abs ` ( B ` v ) ) <_ 1 )
    ) $.
  rmwide221.3 $e |- ( ( ( ph /\ x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0 /\ A
    C_ dom ( CC _D y ) ) } ) /\ ps ) -> ( ph /\ x e. { y e. ( CC ^m A ) | ( (
    y ` 0 ) = 0 /\ A C_ dom ( CC _D y ) ) } ) ) $.
  rmwide221.4 $e |- ( ( ( ph /\ x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0 /\ A
    C_ dom ( CC _D y ) ) } ) /\ ps ) -> ( ( z : NN --> NN /\ A. u e. NN ( z `
    ( u + 1 ) ) e. ( ZZ>= ` ( ( z ` u ) + 1 ) ) ) /\ A. e e. ~P A ( ( (
    TopOpen ` CCfld ) |`t e ) e. Comp -> ( f e. NN |-> ( ( ( ( w e. NN |-> ( t
    e. A |-> ( ( 1 / 2 ) x. ( ( B ` t ) ^ w ) ) ) ) o. z ) ` f ) |` e ) ) (
    ~~>u ` e ) ( x |` e ) ) ) ) $.
  rmwide221.5 $e |- ( ( ( ph /\ x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0 /\ A
    C_ dom ( CC _D y ) ) } ) /\ ps ) -> A. e e. ~P A ( ( ( TopOpen ` CCfld )
    |`t e ) e. Comp -> ( f e. NN |-> ( ( ( ( w e. NN |-> ( t e. A |-> ( ( 1 /
    2 ) x. ( ( B ` t ) ^ w ) ) ) ) o. z ) ` f ) |` e ) ) ( ~~>u ` e ) ( x |` e
    ) ) ) $.
  $( Shared derivation using exlimdv, rexlimdva, ex, rmanpldisk, simp1d. $)
  rmwide221 $p |- ( ph -> ( E. z E. x e. { y e. ( CC ^m A ) | ( ( y ` 0 ) = 0
    /\ A C_ dom ( CC _D y ) ) } ps -> B e. { y e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m A ) | ( ( y ` 0 ) = 0 /\ A C_ dom ( CC _D y ) ) } ) ) $=
    wph wps vx cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA
      cmap co crab wrex cB cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss
      wa vy cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab wcel vz wph wps
      cB cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab wcel vx cc0 vy cv cfv cc0 wceq cA
      cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wph vx cv cc0 vy cv cfv
      cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa wps
      cB cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab wcel wph vx cv cc0 vy cv cfv cc0
      wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa wps wa
      cA vw vv vu cB vz cv vx cv vy vt wph vx cv cc0 vy cv cfv cc0 wceq cA cc
      vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa wps wa cA ccnfld
      ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel
      rmwide221.1 simp1d wph vx cv cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co
      cdm wss wa vy cc cA cmap co crab wcel wa wps wa cA ccnfld ctopn cfv wcel
      cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel rmwide221.1 simp2d
      wph vx cv cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA
      cmap co crab wcel wa wps wa cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld
      ctopn cfv cA crest co csconn wcel rmwide221.1 simp3d wph vx cv cc0 vy cv
      cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa
      wps wa cB cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA
      cmap co crab wcel vv cv cB cfv cabs cfv c1 cle wbr vv cA wral
      rmwide221.2 simpld wph vx cv cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co
      cdm wss wa vy cc cA cmap co crab wcel wa wps wa cB cc0 vy cv cfv cc0
      wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel vv cv cB
      cfv cabs cfv c1 cle wbr vv cA wral rmwide221.2 simprd wph vx cv cc0 vy
      cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel
      wa wps wa wph vx cv cc0 vy cv cfv cc0 wceq cA cc vy cv cdv co cdm wss wa
      vy cc cA cmap co crab wcel rmwide221.3 simprd wph vx cv cc0 vy cv cfv
      cc0 wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa wps
      wa cn cn vz cv wf vu cv c1 caddc co vz cv cfv vu cv vz cv cfv c1 caddc
      co cuz cfv wcel vu cn wral wa ccnfld ctopn cfv ve cv crest co ccmp wcel
      vf cn vf cv vw cn vt cA c1 c2 cdiv co vt cv cB cfv vw cv cexp co cmul co
      cmpt cmpt vz cv ccom cfv ve cv cres cmpt vx cv ve cv cres ve cv culm cfv
      wbr wi ve cA cpw wral rmwide221.4 simpld wph vx cv cc0 vy cv cfv cc0
      wceq cA cc vy cv cdv co cdm wss wa vy cc cA cmap co crab wcel wa wps wa
      cA vv vf vu vx cv vw cn vt cA c1 c2 cdiv co vt cv cB cfv vw cv cexp co
      cmul co cmpt cmpt vz cv ccom ve rmwide221.5 rmbllimpt rmanpldisk ex
      rexlimdva exlimdv $.
$}
${
  $d a i j n r k s m b $.
  $d a A $.
  $d a F $.
  $d i A $.
  $d i F $.
  $d j A $.
  $d j F $.
  $d n A $.
  $d n F $.
  $d r A $.
  $d r F $.
  $d k A $.
  $d k F $.
  $d s A $.
  $d s F $.
  $d m A $.
  $d m F $.
  $d b A $.
  $d b F $.
  $( A normalized holomorphic function bounded by one maps into the open disk
    if its scaled powers have a locally uniformly convergent subsequence with
    normalized holomorphic limit. $)
  rmanpmax $p |- ( ( ( A e. ( TopOpen ` CCfld ) /\ 0 e. A /\ ( ( TopOpen `
    CCfld ) |`t A ) e. SConn ) /\ ( F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0
    /\ A C_ dom ( CC _D r ) ) } /\ A. j e. A ( abs ` ( F ` j ) ) <_ 1 ) ) -> (
    E. k E. s e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r )
    ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e. ( ZZ>= ` ( ( k `
    n ) + 1 ) ) ) /\ A. b e. ~P A ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> (
    m e. NN |-> ( ( ( ( i e. NN |-> ( a e. A |-> ( ( 1 / 2 ) x. ( ( F ` a ) ^
    i ) ) ) ) o. k ) ` m ) |` b ) ) ( ~~>u ` b ) ( s |` b ) ) ) -> F e. { r e.
    ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom (
    CC _D r ) ) } ) ) $=
    cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn
      wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa
      cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co
      cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv
      wbr wi vb cA cpw wral wa vs vr vk vi vj vn va cA cF vb vm cA ccnfld
      ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a
      cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co
      crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa vs cv cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel
      wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc
      co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel
      vm cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co
      cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv
      wbr wi vb cA cpw wral wa wa cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld
      ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wa cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn
      cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wcel wa cn cn vk cv wf vn cv c1 caddc
      co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2
      cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa wa
      cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn
      wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa
      vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap
      co crab wcel cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA
      crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr
      vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel wa cn cn vk cv wf vn cv c1 caddc co vk cv
      cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn
      cfv vb cv crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2 cdiv co va cv
      cF cfv vi cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs
      cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa simpl simpld
      simpld cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co
      csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral
      wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv
      vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi
      cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv
      cres vb cv culm cfv wbr wi vb cA cpw wral wa wa cA ccnfld ctopn cfv wcel
      cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj
      cv cF cfv cabs cfv c1 cle wbr vj cA wral wa cA ccnfld ctopn cfv wcel cc0
      cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel wa cn cn vk cv
      wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel
      vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi
      cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA
      cpw wral wa wa cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA
      crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr
      vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel cA ccnfld ctopn cfv wcel cc0 cA wcel
      ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv
      cabs cfv c1 cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel wa cn cn vk cv wf vn
      cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn
      wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cn va
      cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt vk cv ccom
      cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw
      wral wa simpl simpld simprd cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld
      ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wcel wa cn cn vk cv wf vn cv c1 caddc
      co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2
      cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb
      cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa
      simpl cA ccnfld ctopn cfv wcel cc0 cA wcel ccnfld ctopn cfv cA crest co
      csconn wcel w3a cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral
      wa wa vs cv cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv
      vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi
      cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv
      cres vb cv culm cfv wbr wi vb cA cpw wral wa simpr cA ccnfld ctopn cfv
      wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel
      vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel wa cn
      cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz
      cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn
      vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt
      cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr
      wi vb cA cpw wral wa wa cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv
      vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv
      crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi
      cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv
      cres vb cv culm cfv wbr wi vb cA cpw wral cA ccnfld ctopn cfv wcel cc0
      cA wcel ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral wa wa vs cv cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel wa cn cn vk cv
      wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel
      vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv vi
      cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt vk
      cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv wbr wi vb cA
      cpw wral wa simpr simprd rmwide221 $.
  rmanpnorm.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanpnorm.2 $e |- ( ph -> 0 e. A ) $.
  rmanpnorm.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanpnorm.4 $e |- ( ph -> F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_
    dom ( CC _D r ) ) } ) $.
  rmanpnorm.5 $e |- ( ph -> A. j e. A ( abs ` ( F ` j ) ) <_ 1 ) $.
  rmanpnorm.6 $e |- ( ph -> E. k E. s e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0
    /\ A C_ dom ( CC _D r ) ) } ( ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1
    ) ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) ) /\ A. b e. ~P A ( ( ( TopOpen `
    CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( ( i e. NN |-> ( a e. A |->
    ( ( 1 / 2 ) x. ( ( F ` a ) ^ i ) ) ) ) o. k ) ` m ) |` b ) ) ( ~~>u ` b )
    ( s |` b ) ) ) ) $.
  $( Open-disk membership from complex-valued subsequence compactness applied
    to the sequence of half-scaled positive integral powers. $)
  rmanpnorm $p |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A )
    | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $=
    wph cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral wa ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co
      cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs cv vb cv cres vb cv culm cfv
      wbr wi vb cA cpw wral wa vs cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wrex vk wex cF cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA
      cmap co crab wcel rmanpnorm.6 wph cA ccnfld ctopn cfv wcel cc0 cA wcel
      ccnfld ctopn cfv cA crest co csconn wcel w3a cF cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv
      cabs cfv c1 cle wbr vj cA wral wa cn cn vk cv wf vn cv c1 caddc co vk cv
      cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral wa ccnfld ctopn
      cfv vb cv crest co ccmp wcel vm cn vm cv vi cn va cA c1 c2 cdiv co va cv
      cF cfv vi cv cexp co cmul co cmpt cmpt vk cv ccom cfv vb cv cres cmpt vs
      cv vb cv cres vb cv culm cfv wbr wi vb cA cpw wral wa vs cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wrex vk wex
      cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs
      cmin ccom cbl cfv co cA cmap co crab wcel wi wph cA ccnfld ctopn cfv
      wcel cc0 cA wcel ccnfld ctopn cfv cA crest co csconn wcel rmanpnorm.1
      rmanpnorm.2 rmanpnorm.3 3jca wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral rmanpnorm.4 rmanpnorm.5 jca cA vi vj vk vm vn cF vs
      vr va vb rmanpmax syl2anc mpd $.
$}
