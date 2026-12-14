${
  rmanpls.z $e |- ( ph -> Z e. ( 0 ( ball ` ( abs o. - ) ) ( 1 / 2 ) ) ) $.
  $( A point in the half-radius disk has modulus less than one half. $)
  rmanpls $p |- ( ph -> ( abs ` Z ) < ( 1 / 2 ) ) $=
    wph cZ cc0 cmin co cabs cfv cZ cabs cfv c1 c2 cdiv co clt wph cZ cc0 cmin
      co cZ cabs wph cZ wph cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cc cZ
      wph cc0 c1 c2 cdiv co wph 0cnd wph c1 c2 cdiv co c1 c2 cdiv co cr wcel
      wph halfre a1i cc0 c1 c2 cdiv co clt wbr wph halfgt0 a1i elrpd rmanbss
      rmanpls.z sseldd subid1d fveq2d wph cZ cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co wcel cZ cc0 cmin co cabs cfv c1 c2 cdiv co clt wbr rmanpls.z
      wph cc0 c1 c2 cdiv co cZ wph 0cnd wph c1 c2 cdiv co c1 c2 cdiv co cr
      wcel wph halfre a1i cc0 c1 c2 cdiv co clt wbr wph halfgt0 a1i elrpd wph
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cc cZ wph cc0 c1 c2 cdiv co
      wph 0cnd wph c1 c2 cdiv co c1 c2 cdiv co cr wcel wph halfre a1i cc0 c1
      c2 cdiv co clt wbr wph halfgt0 a1i elrpd rmanbss rmanpls.z sseldd
      rmanbel mpbid eqbrtrrd $.
$}

${
  rmanplcn.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanplcn.2 $e |- ( ph -> W e. ( A -cn-> CC ) ) $.
  $( View a complex-valued continuous map as a continuous map for the induced
    topology. $)
  rmanplcn $p |- ( ph -> W e. ( ( ( TopOpen ` CCfld ) |`t A ) Cn ( TopOpen `
    CCfld ) ) ) $=
    wph cW ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc crest co ccn co
      ccnfld ctopn cfv cA crest co ccnfld ctopn cfv ccn co wph cW cA cc ccncf
      co ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cc crest co ccn co
      rmanplcn.2 wph cA cc wss cc cc wss cA cc ccncf co ccnfld ctopn cfv cA
      crest co ccnfld ctopn cfv cc crest co ccn co wceq wph cA rmanplcn.1
      rmanopss cc cc wss wph cc ssid a1i cA cc ccnfld ctopn cfv ccnfld ctopn
      cfv cA crest co ccnfld ctopn cfv cc crest co ccnfld ctopn cfv eqid
      ccnfld ctopn cfv cA crest co eqid ccnfld ctopn cfv cc crest co eqid
      cncfcn syl2anc eleqtrd ccnfld ctopn cfv cc crest co ccnfld ctopn cfv
      ccnfld ctopn cfv cA crest co ccn ccnfld ctopn cfv ctop wcel ccnfld ctopn
      cfv cc crest co ccnfld ctopn cfv wceq ccnfld ctopn cfv ccnfld ctopn cfv
      eqid cnfldtop ccnfld ctopn cfv ctop cc unicntop restid ax-mp oveq2i
      eleqtrdi $.
$}

${
  rmanplco.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanplco.2 $e |- ( ph -> 0 e. A ) $.
  rmanplco.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanplco.4 $e |- ( ph -> W e. ( A -cn-> CC ) ) $.
  rmanplco.5 $e |- ( ph -> ( W ` 0 ) = 0 ) $.
  rmanplco.6 $e |- ( ph -> ( `' W " { 0 } ) = ( `' W " ( 0 ( ball ` ( abs o. -
    ) ) ( 1 / 2 ) ) ) ) $.
  $( If the zero fiber is also the preimage of the half-radius disk, it is
    both open and closed in the connected domain. $)
  rmanplco $p |- ( ph -> ( `' W " { 0 } ) = A ) $=
    wph cW ccnv cc0 csn cima ccnfld ctopn cfv cA crest co cuni cA wph cW ccnv
      cc0 csn cima ccnfld ctopn cfv cA crest co ccnfld ctopn cfv cA crest co
      cuni ccnfld ctopn cfv cA crest co cuni eqid wph ccnfld ctopn cfv cA
      crest co cpconn wcel ccnfld ctopn cfv cA crest co cconn wcel wph ccnfld
      ctopn cfv cA crest co csconn wcel ccnfld ctopn cfv cA crest co cpconn
      wcel rmanplco.3 ccnfld ctopn cfv cA crest co sconnpconn syl ccnfld ctopn
      cfv cA crest co pconnconn syl wph cW ccnv cc0 csn cima cW ccnv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co cima ccnfld ctopn cfv cA crest co
      rmanplco.6 wph cW ccnfld ctopn cfv cA crest co ccnfld ctopn cfv ccn co
      wcel cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co ccnfld ctopn cfv wcel
      cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima ccnfld ctopn
      cfv cA crest co wcel wph cA cW rmanplco.1 rmanplco.4 rmanplcn wph cc0 c1
      c2 cdiv co wph 0cnd wph c1 c2 cdiv co c1 c2 cdiv co cr wcel wph halfre
      a1i cc0 c1 c2 cdiv co clt wbr wph halfgt0 a1i elrpd rmanbop cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co cW ccnfld ctopn cfv cA crest co ccnfld
      ctopn cfv cnima syl2anc eqeltrd wph cW ccnv cc0 csn cima cc0 wph cc0 cW
      ccnv cc0 csn cima wcel cc0 cA wcel cc0 cW cfv cc0 csn wcel rmanplco.2
      wph cc0 cW cfv cc0 wceq cc0 cW cfv cc0 csn wcel rmanplco.5 cc0 cc wcel
      cc0 cW cfv cc0 csn wcel cc0 cW cfv cc0 wceq wb 0cn cc0 cW cfv cc0 cc
      elsn2g ax-mp sylibr wph cW cA wfn cc0 cW ccnv cc0 csn cima wcel cc0 cA
      wcel cc0 cW cfv cc0 csn wcel wa wb wph cA cc cW wph cW cA cc ccncf co
      wcel cA cc cW wf rmanplco.4 cA cc cW cncff syl ffnd cA cc0 cc0 csn cW
      elpreima syl mpbir2and ne0d wph cW ccnfld ctopn cfv cA crest co ccnfld
      ctopn cfv ccn co wcel cc0 csn ccnfld ctopn cfv ccld cfv wcel cW ccnv cc0
      csn cima ccnfld ctopn cfv cA crest co ccld cfv wcel wph cA cW rmanplco.1
      rmanplco.4 rmanplcn cc0 csn ccnfld ctopn cfv ccld cfv wcel wph ccnfld
      ctopn cfv ct1 wcel cc0 cc wcel cc0 csn ccnfld ctopn cfv ccld cfv wcel
      ccnfld ctopn cfv cha wcel ccnfld ctopn cfv ct1 wcel ccnfld ctopn cfv
      ccnfld ctopn cfv eqid cnfldhaus ccnfld ctopn cfv haust1 ax-mp 0cn cc0
      ccnfld ctopn cfv cc unicntop t1sncld mp2an a1i cc0 csn cW ccnfld ctopn
      cfv cA crest co ccnfld ctopn cfv cnclima syl2anc connclo wph ccnfld
      ctopn cfv ctop wcel cA cc wss cA ccnfld ctopn cfv cA crest co cuni wceq
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtop wph cA rmanplco.1
      rmanopss cA ccnfld ctopn cfv cc unicntop restuni sylancr eqtr4d $.
$}

${
  $d a i n r j x $.
  $d a A $.
  $d a F $.
  $d a K $.
  $d a W $.
  $d i A $.
  $d i F $.
  $d i K $.
  $d i W $.
  $d n A $.
  $d n F $.
  $d n K $.
  $d n W $.
  $d r A $.
  $d r F $.
  $d r K $.
  $d r W $.
  $d j A $.
  $d j F $.
  $d j K $.
  $d j W $.
  $d x A $.
  $d x F $.
  $d x K $.
  $d x W $.
  $d x ph $.
  rmanplzero.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanplzero.2 $e |- ( ph -> 0 e. A ) $.
  rmanplzero.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanplzero.4 $e |- ( ph -> F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_
    dom ( CC _D r ) ) } ) $.
  rmanplzero.5 $e |- ( ph -> A. j e. A ( abs ` ( F ` j ) ) <_ 1 ) $.
  rmanplzero.6 $e |- ( ph -> W e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_
    dom ( CC _D r ) ) } ) $.
  rmanplzero.7 $e |- ( ph -> ( K : NN --> NN /\ A. n e. NN ( K ` ( n + 1 ) )
    e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) ) ) $.
  rmanplzero.8 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( ( ( i e. NN |-> ( a
    e. A |-> ( ( 1 / 2 ) x. ( ( F ` a ) ^ i ) ) ) ) o. K ) ` n ) ` j ) ) ~~> (
    W ` j ) ) $.
  $( A subsequential holomorphic limit of scaled powers vanishes throughout
    the domain. $)
  rmanplzero $p |- ( ph -> ( `' W " { 0 } ) = A ) $=
    wph cA cW rmanplzero.1 rmanplzero.2 rmanplzero.3 wph cA cc cW wph cA cW vr
      rmanplzero.1 rmanplzero.6 rmanncf wph cA cW vr rmanplzero.1 rmanplzero.6
      rmanncd rmancn wph cA cW vr rmanplzero.1 rmanplzero.6 rmannc0 wph vx cW
      ccnv cc0 csn cima cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wph cc0 csn cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cW ccnv wph
      cc0 cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co wph cc0 c1 c2 cdiv co
      wph 0cnd wph c1 c2 cdiv co c1 c2 cdiv co cr wcel wph halfre a1i cc0 c1
      c2 cdiv co clt wbr wph halfgt0 a1i elrpd rmanbctr snssd imass2d wph vx
      cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vx
      cv cW ccnv cc0 csn cima wcel vx cv cA wcel vx cv cW cfv cc0 csn wcel wph
      vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa
      vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      wcel wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima
      wcel wa vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima
      wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv
      co wcel wa wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel simpr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl
      cfv co cima wcel wa cW cA wfn vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin
      ccom cbl cfv co cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co wcel wa wb wph vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel wa cA cc cW wph cA cc cW wf vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wph cA cW vr
      rmanplzero.1 rmanplzero.6 rmanncf adantr ffnd cA vx cv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cW elpreima syl mpbid simpld wph vx cv cW ccnv
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vx cv cW cfv
      cc0 wceq vx cv cW cfv cc0 csn wcel wph vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel wa cA vi vn cF cK cW vx cv vr va wph
      cA ccnfld ctopn cfv wcel vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co cima wcel rmanplzero.1 adantr wph cF cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vx cv cW ccnv
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel rmanplzero.4
      adantr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral wa cn cc0 vr cv cfv cc0 wceq cA cc
      vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co
      crab vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt
      cmpt wf wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa cA ccnfld ctopn cfv wcel cc0 cA wcel wph cA ccnfld ctopn
      cfv wcel vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima
      wcel rmanplzero.1 adantr wph cc0 cA wcel vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel rmanplzero.2 adantr jca wph vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa cF cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel
      vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wph cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel rmanplzero.4
      adantr wph vj cv cF cfv cabs cfv c1 cle wbr vj cA wral vx cv cW ccnv cc0
      c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel rmanplzero.5 adantr
      jca cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs
      cfv c1 cle wbr vj cA wral wa wa cA vi vj cF vr va cA ccnfld ctopn cfv
      wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA
      wral wa wa cA ccnfld ctopn cfv wcel cc0 cA wcel cA ccnfld ctopn cfv wcel
      cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral
      wa simpl simpld cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral wa wa cA ccnfld ctopn cfv wcel cc0
      cA wcel cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF
      cfv cabs cfv c1 cle wbr vj cA wral wa simpl simprd cA ccnfld ctopn cfv
      wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA
      wral wa wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral cA
      ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wa simpr simpld cA ccnfld ctopn cfv wcel cc0 cA wcel
      wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap
      co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa cF cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel
      vj cv cF cfv cabs cfv c1 cle wbr vj cA wral cA ccnfld ctopn cfv wcel cc0
      cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa
      simpr simprd rmanpsq syl2anc wph cn cn cK wf vn cv c1 caddc co cK cfv vn
      cv cK cfv c1 caddc co cuz cfv wcel vn cn wral wa vx cv cW ccnv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co cima wcel rmanplzero.7 adantr wph vx
      cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vx
      cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co wcel
      wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel
      wa vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel
      vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      wcel wa wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel simpr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl
      cfv co cima wcel wa cW cA wfn vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin
      ccom cbl cfv co cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co wcel wa wb wph vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel wa cA cc cW wph cA cc cW wf vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wph cA cW vr
      rmanplzero.1 rmanplzero.6 rmanncf adantr ffnd cA vx cv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cW elpreima syl mpbid simpld wph vx cv cW ccnv
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vn cn vj cv vn
      cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt
      cmpt cK ccom cfv cfv cmpt vj cv cW cfv cli wbr vn cn vx cv vn cv vi cn
      va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom
      cfv cfv cmpt vx cv cW cfv cli wbr vj cA vx cv vj cv vx cv wceq vn cn vj
      cv vn cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co
      cmpt cmpt cK ccom cfv cfv cmpt vn cn vx cv vn cv vi cn va cA c1 c2 cdiv
      co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom cfv cfv cmpt vj
      cv cW cfv vx cv cW cfv cli vj cv vx cv wceq vn cn vj cv vn cv vi cn va
      cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom
      cfv cfv vx cv vn cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co
      cmul co cmpt cmpt cK ccom cfv cfv vj cv vx cv vn cv vi cn va cA c1 c2
      cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom cfv fveq2
      mpteq2dv vj cv vx cv cW fveq2 breq12d wph vn cn vj cv vn cv vi cn va cA
      c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom cfv
      cfv cmpt vj cv cW cfv cli wbr vj cA wral vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel rmanplzero.8 adantr wph vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vx cv cA
      wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co wcel wph
      vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa
      vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel vx
      cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co wcel
      wa wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima
      wcel simpr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa cW cA wfn vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs
      cmin ccom cbl cfv co wcel wa wb wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs
      cmin ccom cbl cfv co cima wcel wa cA cc cW wph cA cc cW wf vx cv cW ccnv
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wph cA cW vr
      rmanplzero.1 rmanplzero.6 rmanncf adantr ffnd cA vx cv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cW elpreima syl mpbid simpld rspcdva wph vx cv
      cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa vj cv
      cF cfv cabs cfv c1 cle wbr vx cv cF cfv cabs cfv c1 cle wbr vj cA vx cv
      vj cv vx cv wceq vj cv cF cfv cabs cfv vx cv cF cfv cabs cfv c1 cle vj
      cv vx cv wceq vj cv cF cfv vx cv cF cfv cabs vj cv vx cv cF fveq2 fveq2d
      breq1d wph vj cv cF cfv cabs cfv c1 cle wbr vj cA wral vx cv cW ccnv cc0
      c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel rmanplzero.5 adantr
      wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel
      wa vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv
      co wcel wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co wcel wa wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co cima wcel simpr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin
      ccom cbl cfv co cima wcel wa cW cA wfn vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co wcel wa wb wph vx cv cW ccnv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co cima wcel wa cA cc cW wph cA cc cW wf
      vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wph
      cA cW vr rmanplzero.1 rmanplzero.6 rmanncf adantr ffnd cA vx cv cc0 c1
      c2 cdiv co cabs cmin ccom cbl cfv co cW elpreima syl mpbid simpld
      rspcdva wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa vx cv cW cfv wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin
      ccom cbl cfv co cima wcel wa vx cv cA wcel vx cv cW cfv cc0 c1 c2 cdiv
      co cabs cmin ccom cbl cfv co wcel wph vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel wa vx cv cW ccnv cc0 c1 c2 cdiv co
      cabs cmin ccom cbl cfv co cima wcel vx cv cA wcel vx cv cW cfv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co wcel wa wph vx cv cW ccnv cc0 c1 c2
      cdiv co cabs cmin ccom cbl cfv co cima wcel simpr wph vx cv cW ccnv cc0
      c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa cW cA wfn vx cv cW
      ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel vx cv cA wcel
      vx cv cW cfv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co wcel wa wb wph
      vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wa
      cA cc cW wph cA cc cW wf vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom
      cbl cfv co cima wcel wph cA cW vr rmanplzero.1 rmanplzero.6 rmanncf
      adantr ffnd cA vx cv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cW
      elpreima syl mpbid simprd rmanpls rmanplgap cc0 cc wcel vx cv cW cfv cc0
      csn wcel vx cv cW cfv cc0 wceq wb 0cn vx cv cW cfv cc0 cc elsn2g ax-mp
      sylibr wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co
      cima wcel wa cW cA wfn vx cv cW ccnv cc0 csn cima wcel vx cv cA wcel vx
      cv cW cfv cc0 csn wcel wa wb wph vx cv cW ccnv cc0 c1 c2 cdiv co cabs
      cmin ccom cbl cfv co cima wcel wa cA cc cW wph cA cc cW wf vx cv cW ccnv
      cc0 c1 c2 cdiv co cabs cmin ccom cbl cfv co cima wcel wph cA cW vr
      rmanplzero.1 rmanplzero.6 rmanncf adantr ffnd cA vx cv cc0 csn cW
      elpreima syl mpbir2and eqelssd rmanplco $.
$}

${
  $d a i n r j x $.
  $d a A $.
  $d a F $.
  $d a K $.
  $d a W $.
  $d i A $.
  $d i F $.
  $d i K $.
  $d i W $.
  $d n A $.
  $d n F $.
  $d n K $.
  $d n W $.
  $d r A $.
  $d r F $.
  $d r K $.
  $d r W $.
  $d j A $.
  $d j F $.
  $d j K $.
  $d j W $.
  $d x A $.
  $d x F $.
  $d x K $.
  $d x W $.
  $d x ph $.
  rmanpldisk.1 $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmanpldisk.2 $e |- ( ph -> 0 e. A ) $.
  rmanpldisk.3 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t A ) e. SConn ) $.
  rmanpldisk.4 $e |- ( ph -> F e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_
    dom ( CC _D r ) ) } ) $.
  rmanpldisk.5 $e |- ( ph -> A. j e. A ( abs ` ( F ` j ) ) <_ 1 ) $.
  rmanpldisk.6 $e |- ( ph -> W e. { r e. ( CC ^m A ) | ( ( r ` 0 ) = 0 /\ A C_
    dom ( CC _D r ) ) } ) $.
  rmanpldisk.7 $e |- ( ph -> ( K : NN --> NN /\ A. n e. NN ( K ` ( n + 1 ) )
    e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) ) ) $.
  rmanpldisk.8 $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( ( ( i e. NN |-> ( a
    e. A |-> ( ( 1 / 2 ) x. ( ( F ` a ) ^ i ) ) ) ) o. K ) ` n ) ` j ) ) ~~> (
    W ` j ) ) $.
  $( The original map takes values in the open disk whenever its scaled powers
    have a pointwise convergent subsequence with a normalized holomorphic
    limit. $)
  rmanpldisk $p |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A
    ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $=
    wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv cc0
      wceq cA cc cF cdv co cdm wss wa wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv
      cdv co cdm wss wa vr cc0 c1 cabs cmin ccom cbl cfv co cA cmap co crab
      wcel wph cF cc0 c1 cabs cmin ccom cbl cfv co cA cmap co wcel cc0 cF cfv
      cc0 wceq cA cc cF cdv co cdm wss wa wph cc0 c1 cabs cmin ccom cbl cfv co
      cA cF ccnfld ctopn cfv ccnfld ctopn cfv cc0 c1 cabs cmin ccom cbl cfv co
      ccnfld ctopn cfv wcel wph rmdkbop a1i rmanpldisk.1 wph cF cA wfn vx cv
      cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel vx cA wral cA cc0 c1 cabs
      cmin ccom cbl cfv co cF wf wph cA cc cF wph cA cF vr rmanpldisk.1
      rmanpldisk.4 rmanncf ffnd wph vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv
      co wcel vx cA wph vx cv cA wcel wa vx cv cF cfv cc wcel vx cv cF cfv
      cabs cfv c1 clt wbr vx cv cF cfv cc0 c1 cabs cmin ccom cbl cfv co wcel
      wph vx cv cA wcel wa cA cc vx cv cF wph vx cv cA wcel wa cA cF vr wph cA
      ccnfld ctopn cfv wcel vx cv cA wcel rmanpldisk.1 adantr wph cF cc0 vr cv
      cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vx
      cv cA wcel rmanpldisk.4 adantr rmanncf wph vx cv cA wcel simpr ffvelcdmd
      wph vx cv cA wcel wa cA vi vn cF cK cW vx cv vr va wph cA ccnfld ctopn
      cfv wcel vx cv cA wcel rmanpldisk.1 adantr wph cF cc0 vr cv cfv cc0 wceq
      cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vx cv cA wcel
      rmanpldisk.4 adantr wph vx cv cA wcel wa cA ccnfld ctopn cfv wcel cc0 cA
      wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA
      cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa cn cc0
      vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc0 c1 cabs cmin
      ccom cbl cfv co cA cmap co crab vi cn va cA c1 c2 cdiv co va cv cF cfv
      vi cv cexp co cmul co cmpt cmpt wf wph vx cv cA wcel wa cA ccnfld ctopn
      cfv wcel cc0 cA wcel wph cA ccnfld ctopn cfv wcel vx cv cA wcel
      rmanpldisk.1 adantr wph cc0 cA wcel vx cv cA wcel rmanpldisk.2 adantr
      jca wph vx cv cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co
      cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr
      vj cA wral wph cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc cA cmap co crab wcel vx cv cA wcel rmanpldisk.4 adantr wph vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral vx cv cA wcel rmanpldisk.5 adantr
      jca cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA
      cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs
      cfv c1 cle wbr vj cA wral wa wa cA vi vj cF vr va cA ccnfld ctopn cfv
      wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA
      wral wa wa cA ccnfld ctopn cfv wcel cc0 cA wcel cA ccnfld ctopn cfv wcel
      cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa
      vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral
      wa simpl simpld cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv
      cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv
      cF cfv cabs cfv c1 cle wbr vj cA wral wa wa cA ccnfld ctopn cfv wcel cc0
      cA wcel cA ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0
      wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF
      cfv cabs cfv c1 cle wbr vj cA wral wa simpl simprd cA ccnfld ctopn cfv
      wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss
      wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA
      wral wa wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral cA
      ccnfld ctopn cfv wcel cc0 cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr
      cv cdv co cdm wss wa vr cc cA cmap co crab wcel vj cv cF cfv cabs cfv c1
      cle wbr vj cA wral wa simpr simpld cA ccnfld ctopn cfv wcel cc0 cA wcel
      wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap
      co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa wa cF cc0 vr
      cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc cA cmap co crab wcel
      vj cv cF cfv cabs cfv c1 cle wbr vj cA wral cA ccnfld ctopn cfv wcel cc0
      cA wcel wa cF cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vj cv cF cfv cabs cfv c1 cle wbr vj cA wral wa
      simpr simprd rmanpsq syl2anc wph cn cn cK wf vn cv c1 caddc co cK cfv vn
      cv cK cfv c1 caddc co cuz cfv wcel vn cn wral wa vx cv cA wcel
      rmanpldisk.7 adantr wph vx cv cA wcel simpr wph vx cv cA wcel wa vn cn
      vj cv vn cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co
      cmpt cmpt cK ccom cfv cfv cmpt vj cv cW cfv cli wbr vn cn vx cv vn cv vi
      cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK
      ccom cfv cfv cmpt vx cv cW cfv cli wbr vj cA vx cv vj cv vx cv wceq vn
      cn vj cv vn cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul
      co cmpt cmpt cK ccom cfv cfv cmpt vn cn vx cv vn cv vi cn va cA c1 c2
      cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom cfv cfv
      cmpt vj cv cW cfv vx cv cW cfv cli vj cv vx cv wceq vn cn vj cv vn cv vi
      cn va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK
      ccom cfv cfv vx cv vn cv vi cn va cA c1 c2 cdiv co va cv cF cfv vi cv
      cexp co cmul co cmpt cmpt cK ccom cfv cfv vj cv vx cv vn cv vi cn va cA
      c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom cfv
      fveq2 mpteq2dv vj cv vx cv cW fveq2 breq12d wph vn cn vj cv vn cv vi cn
      va cA c1 c2 cdiv co va cv cF cfv vi cv cexp co cmul co cmpt cmpt cK ccom
      cfv cfv cmpt vj cv cW cfv cli wbr vj cA wral vx cv cA wcel rmanpldisk.8
      adantr wph vx cv cA wcel simpr rspcdva wph vx cv cA wcel wa vj cv cF cfv
      cabs cfv c1 cle wbr vx cv cF cfv cabs cfv c1 cle wbr vj cA vx cv vj cv
      vx cv wceq vj cv cF cfv cabs cfv vx cv cF cfv cabs cfv c1 cle vj cv vx
      cv wceq vj cv cF cfv vx cv cF cfv cabs vj cv vx cv cF fveq2 fveq2d
      breq1d wph vj cv cF cfv cabs cfv c1 cle wbr vj cA wral vx cv cA wcel
      rmanpldisk.5 adantr wph vx cv cA wcel simpr rspcdva wph vx cv cA wcel wa
      vx cv cW cfv cabs cfv cc0 c1 c2 cdiv co clt wph vx cv cA wcel wa vx cv
      cW cfv cabs cfv cc0 cabs cfv cc0 wph vx cv cA wcel wa vx cv cW cfv cc0
      cabs wph vx cv cA wcel wa vx cv cW cfv cc0 wph vx cv cA wcel wa vx cv cA
      wcel vx cv cW cfv cc0 csn wcel wph vx cv cA wcel wa vx cv cW ccnv cc0
      csn cima wcel vx cv cA wcel vx cv cW cfv cc0 csn wcel wa wph vx cv cA
      wcel wa vx cv cA cW ccnv cc0 csn cima wph vx cv cA wcel simpr wph cW
      ccnv cc0 csn cima cA wceq vx cv cA wcel wph cA vi vj vn cF cK cW vr va
      rmanpldisk.1 rmanpldisk.2 rmanpldisk.3 rmanpldisk.4 rmanpldisk.5
      rmanpldisk.6 rmanpldisk.7 rmanpldisk.8 rmanplzero adantr eleqtrrd wph vx
      cv cA wcel wa cW cA wfn vx cv cW ccnv cc0 csn cima wcel vx cv cA wcel vx
      cv cW cfv cc0 csn wcel wa wb wph vx cv cA wcel wa cA cc cW wph vx cv cA
      wcel wa cA cW vr wph cA ccnfld ctopn cfv wcel vx cv cA wcel rmanpldisk.1
      adantr wph cW cc0 vr cv cfv cc0 wceq cA cc vr cv cdv co cdm wss wa vr cc
      cA cmap co crab wcel vx cv cA wcel rmanpldisk.6 adantr rmanncf ffnd cA
      vx cv cc0 csn cW elpreima syl mpbid simprd elsnd fveq2d abs0 eqtrdi
      halfgt0 eqbrtrdi rmanplin vx cv cF cfv rmdkbel sylanbrc ralrimiva vx cA
      cc0 c1 cabs cmin ccom cbl cfv co cF ffnfv sylanbrc elmapdd wph cc0 cF
      cfv cc0 wceq cA cc cF cdv co cdm wss wph cA cF vr rmanpldisk.1
      rmanpldisk.4 rmannc0 wph cA cF vr rmanpldisk.1 rmanpldisk.4 rmanncd jca
      jca cA cF vr rmexnormel sylibr $.
$}
