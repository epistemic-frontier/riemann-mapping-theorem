${
  $d j A $.
  $d j X $.
  $d j H $.
  $d j F $.
  $d j n $.
  $d n X $.
  rmpt.j $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( H ` n ) ` j ) ) ~~> ( F ` j
    ) ) $.
  rmpt.x $e |- ( ph -> X e. A ) $.
  $( Pointwise convergence specialized at the marked point. $)
  rmpt $p |- ( ph -> ( n e. NN |-> ( ( H ` n ) ` X ) ) ~~> ( F ` X ) ) $=
    wph vn cn vj cv vn cv cH cfv cfv cmpt vj cv cF cfv cli wbr vj cA wral vn
      cn cX vn cv cH cfv cfv cmpt cX cF cfv cli wbr rmpt.j wph cX cA wcel vn
      cn vj cv vn cv cH cfv cfv cmpt vj cv cF cfv cli wbr vj cA wral vn cn cX
      vn cv cH cfv cfv cmpt cX cF cfv cli wbr wi rmpt.x vn cn vj cv vn cv cH
      cfv cfv cmpt vj cv cF cfv cli wbr vn cn cX vn cv cH cfv cfv cmpt cX cF
      cfv cli wbr vj cX cA vj cv cX wceq vn cn vj cv vn cv cH cfv cfv cmpt vn
      cn cX vn cv cH cfv cfv cmpt vj cv cF cfv cX cF cfv cli vj cv cX wceq vn
      cn vj cv vn cv cH cfv cfv cX vn cv cH cfv cfv vj cv cX vn cv cH cfv
      fveq2 mpteq2dv vj cv cX cF fveq2 breq12d rspcv syl mpd $.
$}

${
  $d d A $.
  $d d X $.
  $d l A $.
  $d l X $.
  $d g A $.
  $d g X $.
  $d h A $.
  $d h X $.
  $d z A $.
  $d z X $.
  $d d l g h z $.
  $d g ph $.
  $d h ph $.
  $d h C $.
  $d g C $.
  rmreadre.d $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( ( d
    ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - ) )
    1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1 )
    C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmreadre.m $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmreadre.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmreadre.x $e |- ( ph -> X e. A ) $.
  $( The evaluation modulus is real on the whole candidate family. $)
  rmreadre $p |- ( ph -> M : C --> RR ) $=
    wph cC cc0 c1 cicc co cr cM wph vz cc0 c1 cabs cmin ccom cbl cfv co cC vg
      vh cM cX vz cv cabs cfv c1 clt wbr vz cc crab cc0 c1 cabs cmin ccom cbl
      cfv co vz rmdkeq eqcomi rmreadre.m wph cX vg cv cfv cc0 c1 cabs cmin
      ccom cbl cfv co wcel vg cC wph vg cv cC wcel wa cA cc0 c1 cabs cmin ccom
      cbl cfv co cX vg cv wph vg cv cC wcel wa cA cc0 c1 cabs cmin ccom cbl
      cfv co cC vg cv vd vl rmreadre.d wph cA ccnfld ctopn cfv wcel vg cv cC
      wcel rmreadre.op adantr cc0 c1 cabs cmin ccom cbl cfv co ccnfld ctopn
      cfv wcel wph vg cv cC wcel wa rmdkbop a1i wph vg cv cC wcel simpr
      rmcandf wph cX cA wcel vg cv cC wcel rmreadre.x adantr ffvelcdmd
      ralrimiva rmexbnd cc0 c1 cicc co cr wss wph cc0 cr wcel c1 cr wcel cc0
      c1 cicc co cr wss 0re 1re cc0 c1 iccssre mp2an a1i fssd $.
$}

${
  $d z A $.
  $d z X $.
  $d z H $.
  $d z K $.
  $d z F $.
  $d z C $.
  $d j A $.
  $d j X $.
  $d j H $.
  $d j K $.
  $d j F $.
  $d j C $.
  $d n A $.
  $d n X $.
  $d n H $.
  $d n K $.
  $d n F $.
  $d n C $.
  $d h A $.
  $d h X $.
  $d h H $.
  $d h K $.
  $d h F $.
  $d h C $.
  $d z j n h $.
  $d z M $.
  $d j M $.
  $d n M $.
  rmvalueseq.m $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmvalueseq.f $e |- ( ph -> H : NN --> C ) $.
  rmvalueseq.k $e |- ( ph -> ( K : NN --> NN /\ A. n e. NN ( K ` ( n + 1 ) )
    e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) ) ) $.
  rmvalueseq.p $e |- ( ph -> A. j e. A ( n e. NN |-> ( ( ( H o. K ) ` n ) ` j
    ) ) ~~> ( F ` j ) ) $.
  rmvalueseq.e $e |- ( ph -> F e. C ) $.
  rmvalueseq.x $e |- ( ph -> X e. A ) $.
  $( A convergent subsequence in the paired family yields an attained
    subsequential limit of the readings. $)
  rmvalueseq $p |- ( ph -> E. z e. C ( K : NN --> NN /\ A. n e. NN ( K ` ( n +
    1 ) ) e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) /\ ( M o. ( H o. K ) ) ~~> ( M ` z )
    ) ) $=
    wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral cM cH cK ccom ccom vz cv cM cfv cli wbr w3a cn cn cK wf
      vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn
      wral cM cH cK ccom ccom cF cM cfv cli wbr w3a vz cF cC vz cv cF wceq cM
      cH cK ccom ccom vz cv cM cfv cli wbr cM cH cK ccom ccom cF cM cfv cli
      wbr cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz
      cfv wcel vn cn wral vz cv cF wceq vz cv cM cfv cF cM cfv cM cH cK ccom
      ccom cli vz cv cF cM fveq2 breq2d 3anbi3d rmvalueseq.e wph cn cn cK wf
      vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn
      wral cM cH cK ccom ccom cF cM cfv cli wbr wph cn cn cK wf vn cv c1 caddc
      co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn wral rmvalueseq.k
      simpld wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co
      cuz cfv wcel vn cn wral rmvalueseq.k simprd wph cC vh vn cH cK ccom cM
      cX cF rmvalueseq.m wph cn cn cC cH cK rmvalueseq.f wph cn cn cK wf vn cv
      c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn wral
      rmvalueseq.k simpld fcod rmvalueseq.e wph cA vj vn cF cH cK ccom cX
      rmvalueseq.p rmvalueseq.x rmpt rmseqeval 3jca rspcedvdw $.
$}

${
  $d j A $.
  $d j X $.
  $d j H $.
  $d j L $.
  $d j K $.
  $d j F $.
  $d j G $.
  $d j C $.
  $d n A $.
  $d n X $.
  $d n H $.
  $d n L $.
  $d n K $.
  $d n F $.
  $d n G $.
  $d n C $.
  $d b A $.
  $d b X $.
  $d b H $.
  $d b L $.
  $d b K $.
  $d b F $.
  $d b G $.
  $d b C $.
  $d m A $.
  $d m X $.
  $d m H $.
  $d m L $.
  $d m K $.
  $d m F $.
  $d m G $.
  $d m C $.
  $d r A $.
  $d r X $.
  $d r H $.
  $d r L $.
  $d r K $.
  $d r F $.
  $d r G $.
  $d r C $.
  $d h A $.
  $d h X $.
  $d h H $.
  $d h L $.
  $d h K $.
  $d h F $.
  $d h G $.
  $d h C $.
  $d z A $.
  $d z X $.
  $d z H $.
  $d z L $.
  $d z K $.
  $d z F $.
  $d z G $.
  $d z C $.
  $d j n b m r h z $.
  $d d A $.
  $d d X $.
  $d d H $.
  $d d L $.
  $d d K $.
  $d d F $.
  $d d G $.
  $d d h $.
  $d d j $.
  $d d n $.
  $d d b $.
  $d d m $.
  $d d r $.
  $d d z $.
  $d l A $.
  $d l X $.
  $d l H $.
  $d l L $.
  $d l K $.
  $d l F $.
  $d l G $.
  $d l h $.
  $d l j $.
  $d l n $.
  $d l b $.
  $d l m $.
  $d l r $.
  $d l z $.
  $d d l $.
  $d z M $.
  $d j M $.
  $d n M $.
  rmlimvalue.d $e |- C = { d e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m A ) | ( (
    d ` 0 ) = 0 /\ A C_ dom ( CC _D d ) /\ E. l e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) C_ dom ( CC _D l ) /\ ( l o. d ) = ( _I |` A ) ) ) } $.
  rmlimvalue.m $e |- M = ( h e. C |-> ( abs ` ( h ` X ) ) ) $.
  rmlimvalue.op $e |- ( ph -> A e. ( TopOpen ` CCfld ) ) $.
  rmlimvalue.x $e |- ( ph -> X e. A ) $.
  rmlimvalue.h $e |- ( ph -> H : NN --> C ) $.
  rmlimvalue.norm $e |- ( ph -> H : NN --> { r e. ( ( 0 ( ball ` ( abs o. - )
    ) 1 ) ^m A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmlimvalue.l $e |- ( ph -> L : NN --> { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1
    ) ^m ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` (
    abs o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmlimvalue.pair $e |- ( ph -> A. n e. NN ( ( L ` n ) o. ( H ` n ) ) = ( _I
    |` A ) ) $.
  rmlimvalue.f $e |- ( ph -> F e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    A ) | ( ( r ` 0 ) = 0 /\ A C_ dom ( CC _D r ) ) } ) $.
  rmlimvalue.g $e |- ( ph -> G e. { r e. ( ( 0 ( ball ` ( abs o. - ) ) 1 ) ^m
    ( 0 ( ball ` ( abs o. - ) ) 1 ) ) | ( ( r ` 0 ) = 0 /\ ( 0 ( ball ` ( abs
    o. - ) ) 1 ) C_ dom ( CC _D r ) ) } ) $.
  rmlimvalue.limits $e |- ( ph -> ( ( K : NN --> NN /\ A. n e. NN ( K ` ( n +
    1 ) ) e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) ) /\ A. j e. A ( n e. NN |-> ( ( ( H
    o. K ) ` n ) ` j ) ) ~~> ( F ` j ) /\ A. b e. ~P ( 0 ( ball ` ( abs o. - )
    ) 1 ) ( ( ( TopOpen ` CCfld ) |`t b ) e. Comp -> ( m e. NN |-> ( ( ( L o.
    K ) ` m ) |` b ) ) ( ~~>u ` b ) ( G |` b ) ) ) ) $.
  $( At a common limit the left inverse survives. This avoids a separate
    univalence theorem about limits. $)
  rmlimvalue $p |- ( ph -> E. z e. C ( K : NN --> NN /\ A. n e. NN ( K ` ( n +
    1 ) ) e. ( ZZ>= ` ( ( K ` n ) + 1 ) ) /\ ( M o. ( H o. K ) ) ~~> ( M ` z )
    ) ) $=
    wph vz cA cC vh vj vn cF cH cK cM cX rmlimvalue.m rmlimvalue.h wph cn cn
      cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn
      cn wral wa vn cn vj cv vn cv cH cK ccom cfv cfv cmpt vj cv cF cfv cli
      wbr vj cA wral ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL
      cK ccom cfv vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi vb cc0
      c1 cabs cmin ccom cbl cfv co cpw wral rmlimvalue.limits simp1d wph cn cn
      cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn
      cn wral wa vn cn vj cv vn cv cH cK ccom cfv cfv cmpt vj cv cF cfv cli
      wbr vj cA wral ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL
      cK ccom cfv vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi vb cc0
      c1 cabs cmin ccom cbl cfv co cpw wral rmlimvalue.limits simp2d wph cA cC
      vj vm vn cF cG cH cL cK vr vb vd vl rmlimvalue.f rmlimvalue.g
      rmlimvalue.norm rmlimvalue.l wph cn cn cK wf vn cv c1 caddc co cK cfv vn
      cv cK cfv c1 caddc co cuz cfv wcel vn cn wral wph cn cn cK wf vn cv c1
      caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv wcel vn cn wral wa vn
      cn vj cv vn cv cH cK ccom cfv cfv cmpt vj cv cF cfv cli wbr vj cA wral
      ccnfld ctopn cfv vb cv crest co ccmp wcel vm cn vm cv cL cK ccom cfv vb
      cv cres cmpt cG vb cv cres vb cv culm cfv wbr wi vb cc0 c1 cabs cmin
      ccom cbl cfv co cpw wral rmlimvalue.limits simp1d simpld rmlimvalue.pair
      wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz
      cfv wcel vn cn wral wa vn cn vj cv vn cv cH cK ccom cfv cfv cmpt vj cv
      cF cfv cli wbr vj cA wral ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv cL cK ccom cfv vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr
      wi vb cc0 c1 cabs cmin ccom cbl cfv co cpw wral rmlimvalue.limits simp2d
      wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz
      cfv wcel vn cn wral wa vn cn vj cv vn cv cH cK ccom cfv cfv cmpt vj cv
      cF cfv cli wbr vj cA wral ccnfld ctopn cfv vb cv crest co ccmp wcel vm
      cn vm cv cL cK ccom cfv vb cv cres cmpt cG vb cv cres vb cv culm cfv wbr
      wi vb cc0 c1 cabs cmin ccom cbl cfv co cpw wral rmlimvalue.limits simp3d
      rmlimvalue.d rmlimvalue.op rmbllimcand rmlimvalue.x rmvalueseq $.
$}
