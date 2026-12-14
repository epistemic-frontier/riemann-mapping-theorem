${
  $d n F $.
  $d n A $.
  $d n X $.
  $d n B $.
  rmdiagpoint.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagpoint.2 $e |- ( ph -> X e. A ) $.
  $( Each coordinate defines a sequence taking values in the target. $)
  rmdiagpoint $p |- ( ph -> ( n e. NN |-> ( ( F ` n ) ` X ) ) : NN --> B ) $=
    wph cn cB cA cmap co cF wf cX cA wcel wa cn cB vn cn cX vn cv cF cfv cfv
      cmpt wf wph cn cB cA cmap co cF wf cX cA wcel rmdiagpoint.1
      rmdiagpoint.2 jca cn cB cA cmap co cF wf cX cA wcel wa vn cn cX vn cv cF
      cfv cfv cB cn cB cA cmap co cF wf cX cA wcel wa vn cv cn wcel wa cA cB
      cX vn cv cF cfv cn cB cA cmap co cF wf cX cA wcel wa vn cv cn wcel wa vn
      cv cF cfv cB cA cmap co wcel cA cB vn cv cF cfv wf cn cB cA cmap co cF
      wf cX cA wcel wa vn cv cn wcel wa cn cB cA cmap co vn cv cF cn cB cA
      cmap co cF wf cX cA wcel wa cn cB cA cmap co cF wf vn cv cn wcel cn cB
      cA cmap co cF wf cX cA wcel simpl adantr cn cB cA cmap co cF wf cX cA
      wcel wa vn cv cn wcel simpr ffvelcdmd vn cv cF cfv cB cA elmapi syl cn
      cB cA cmap co cF wf cX cA wcel wa cX cA wcel vn cv cn wcel cn cB cA cmap
      co cF wf cX cA wcel simpr adantr ffvelcdmd fmpttd syl $.
$}

${
  $d n i $.
  $d n F $.
  $d n A $.
  $d n B $.
  $d n X $.
  $d n K $.
  $d i F $.
  $d i A $.
  $d i B $.
  $d i X $.
  $d i K $.
  $d i ph $.
  rmdiagcompose.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagcompose.2 $e |- ( ph -> X e. A ) $.
  rmdiagcompose.3 $e |- ( ph -> K : NN --> NN ) $.
  $( Taking a subsequence commutes with evaluation at a fixed point. $)
  rmdiagcompose $p |- ( ph -> ( ( n e. NN |-> ( ( F ` n ) ` X ) ) o. K ) = ( n
    e. NN |-> ( ( ( F o. K ) ` n ) ` X ) ) ) $=
    wph vi cn vn cn cX vn cv cF cfv cfv cmpt cK ccom vn cn cX vn cv cF cK ccom
      cfv cfv cmpt wph cn cB vn cn cX vn cv cF cfv cfv cmpt cK ccom wph cn cn
      cB vn cn cX vn cv cF cfv cfv cmpt cK wph cA cB vn cF cX rmdiagcompose.1
      rmdiagcompose.2 rmdiagpoint rmdiagcompose.3 fcod ffnd wph cn cB vn cn cX
      vn cv cF cK ccom cfv cfv cmpt wph cA cB vn cF cK ccom cX wph cn cn cB cA
      cmap co cF cK rmdiagcompose.1 rmdiagcompose.3 fcod rmdiagcompose.2
      rmdiagpoint ffnd wph vi cv cn wcel wa vi cv vn cn cX vn cv cF cfv cfv
      cmpt cK ccom cfv cX vi cv cK cfv cF cfv cfv vi cv vn cn cX vn cv cF cK
      ccom cfv cfv cmpt cfv wph vi cv cn wcel wa vi cv vn cn cX vn cv cF cfv
      cfv cmpt cK ccom cfv vi cv cK cfv vn cn cX vn cv cF cfv cfv cmpt cfv cX
      vi cv cK cfv cF cfv cfv wph vi cv cn wcel wa cn cn vi cv vn cn cX vn cv
      cF cfv cfv cmpt cK wph cn cn cK wf vi cv cn wcel rmdiagcompose.3 adantr
      wph vi cv cn wcel simpr fvco3d wph vi cv cn wcel wa vi cv cK cfv cn wcel
      vi cv cK cfv vn cn cX vn cv cF cfv cfv cmpt cfv cX vi cv cK cfv cF cfv
      cfv wceq wph vi cv cn wcel wa cn cn vi cv cK wph cn cn cK wf vi cv cn
      wcel rmdiagcompose.3 adantr wph vi cv cn wcel simpr ffvelcdmd vn vi cv
      cK cfv cX vn cv cF cfv cfv cX vi cv cK cfv cF cfv cfv cn vn cn cX vn cv
      cF cfv cfv cmpt vn cv vi cv cK cfv wceq cX vn cv cF cfv vi cv cK cfv cF
      cfv vn cv vi cv cK cfv wceq vn cv vi cv cK cfv cF vn cv vi cv cK cfv
      wceq id fveq2d fveq1d vn cn cX vn cv cF cfv cfv cmpt eqid cX vi cv cK
      cfv cF cfv fvex fvmpt syl eqtrd wph vi cv cn wcel wa vi cv vn cn cX vn
      cv cF cK ccom cfv cfv cmpt cfv cX vi cv cF cK ccom cfv cfv cX vi cv cK
      cfv cF cfv cfv wph vi cv cn wcel wa vi cv cn wcel vi cv vn cn cX vn cv
      cF cK ccom cfv cfv cmpt cfv cX vi cv cF cK ccom cfv cfv wceq wph vi cv
      cn wcel simpr vn vi cv cX vn cv cF cK ccom cfv cfv cX vi cv cF cK ccom
      cfv cfv cn vn cn cX vn cv cF cK ccom cfv cfv cmpt vn cv vi cv wceq cX vn
      cv cF cK ccom cfv vi cv cF cK ccom cfv vn cv vi cv wceq vn cv vi cv cF
      cK ccom vn cv vi cv wceq id fveq2d fveq1d vn cn cX vn cv cF cK ccom cfv
      cfv cmpt eqid cX vi cv cF cK ccom cfv fvex fvmpt syl wph vi cv cn wcel
      wa cX vi cv cF cK ccom cfv vi cv cK cfv cF cfv wph vi cv cn wcel wa cn
      cn vi cv cF cK wph cn cn cK wf vi cv cn wcel rmdiagcompose.3 adantr wph
      vi cv cn wcel simpr fvco3d fveq1d eqtrd eqtr4d eqfnfvd $.
$}

${
  $d a b n s t m z $.
  $d a B $.
  $d a C $.
  $d a D $.
  $d a F $.
  $d a X $.
  $d a U $.
  $d a K $.
  $d a A $.
  $d b B $.
  $d b C $.
  $d b D $.
  $d b F $.
  $d b X $.
  $d b U $.
  $d b K $.
  $d b A $.
  $d n B $.
  $d n C $.
  $d n D $.
  $d n F $.
  $d n X $.
  $d n U $.
  $d n K $.
  $d n A $.
  $d s B $.
  $d s C $.
  $d s D $.
  $d s F $.
  $d s X $.
  $d s U $.
  $d s K $.
  $d s A $.
  $d t B $.
  $d t C $.
  $d t D $.
  $d t F $.
  $d t X $.
  $d t U $.
  $d t K $.
  $d t A $.
  $d m B $.
  $d m C $.
  $d m D $.
  $d m F $.
  $d m X $.
  $d m U $.
  $d m K $.
  $d m A $.
  $d z B $.
  $d z C $.
  $d z D $.
  $d z F $.
  $d z X $.
  $d z U $.
  $d z K $.
  $d z A $.
  $d z ph $.
  rmdiagcoordinate.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagcoordinate.2 $e |- ( ph -> X e. A ) $.
  rmdiagcoordinate.3 $e |- ( ph -> X e. D ) $.
  rmdiagcoordinate.4 $e |- ( ph -> B C_ CC ) $.
  rmdiagcoordinate.5 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  rmdiagcoordinate.6 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagcoordinate.7 $e |- ( ph -> C e. TopBases ) $.
  rmdiagcoordinate.8 $e |- ( ph -> ( topGen ` C ) = ( ( TopOpen ` CCfld ) |`t
    B ) ) $.
  rmdiagcoordinate.9 $e |- ( ph -> K : NN --> NN ) $.
  rmdiagcoordinate.10 $e |- ( ph -> A. s e. ( ran ( a e. D , b e. C |-> ( `' (
    n e. NN |-> ( ( F ` n ) ` a ) ) " b ) ) i^i U ) E. t e. NN A. m e. ( ZZ>=
    ` t ) ( K ` m ) e. s ) $.
  $( At a tested coordinate compactness supplies an ultralimit in the target,
    and the selected subsequence converges to it. $)
  rmdiagcoordinate $p |- ( ph -> E. z e. B ( n e. NN |-> ( ( ( F o. K ) ` n )
    ` X ) ) ~~> z ) $=
    wph vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF cfv cfv
      cmpt cfm co cfv cflim co wcel vz cB wrex vn cn cX vn cv cF cK ccom cfv
      cfv cmpt vz cv cli wbr vz cB wrex wph vz cB vn cn cX vn cv cF cfv cfv
      cmpt cU ccnfld ctopn cfv cB crest co wph cB cc wss cc cvv wcel cB cvv
      wcel rmdiagcoordinate.4 cc cvv wcel wph cnex a1i cB cc cvv ssexg syl2anc
      wph ccnfld ctopn cfv cc ctopon cfv wcel cB cc wss ccnfld ctopn cfv cB
      crest co cB ctopon cfv wcel ccnfld ctopn cfv cc ctopon cfv wcel wph
      ccnfld ctopn cfv ccnfld ctopn cfv eqid cnfldtopon a1i rmdiagcoordinate.4
      cB ccnfld ctopn cfv cc resttopon syl2anc rmdiagcoordinate.5
      rmdiagcoordinate.6 wph cA cB vn cF cX rmdiagcoordinate.1
      rmdiagcoordinate.2 rmdiagpoint rmrtuflim wph vz cv ccnfld ctopn cfv cB
      crest co cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel
      vn cn cX vn cv cF cK ccom cfv cfv cmpt vz cv cli wbr vz cB wph vz cv cB
      wcel wa vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF cfv
      cfv cmpt cfm co cfv cflim co wcel vn cn cX vn cv cF cK ccom cfv cfv cmpt
      vz cv cli wbr wph vz cv cB wcel wa vz cv ccnfld ctopn cfv cB crest co cU
      cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wa vn cn cX
      vn cv cF cfv cfv cmpt cK ccom vn cn cX vn cv cF cK ccom cfv cfv cmpt vz
      cv cli wph vz cv cB wcel wa vn cn cX vn cv cF cfv cfv cmpt cK ccom vn cn
      cX vn cv cF cK ccom cfv cfv cmpt wceq vz cv ccnfld ctopn cfv cB crest co
      cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph vn cn
      cX vn cv cF cfv cfv cmpt cK ccom vn cn cX vn cv cF cK ccom cfv cfv cmpt
      wceq vz cv cB wcel wph cA cB vn cF cK cX rmdiagcoordinate.1
      rmdiagcoordinate.2 rmdiagcoordinate.9 rmdiagcompose adantr adantr wph vz
      cv cB wcel wa vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF
      cfv cfv cmpt cfm co cfv cflim co wcel wa vt cB cC cD cU vm vn cF cK cX
      vz cv vs va vb wph vz cv cB wcel wa cB cvv wcel vz cv ccnfld ctopn cfv
      cB crest co cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co
      wcel wph cB cvv wcel vz cv cB wcel wph cB cc wss cc cvv wcel cB cvv wcel
      rmdiagcoordinate.4 cc cvv wcel wph cnex a1i cB cc cvv ssexg syl2anc
      adantr adantr wph vz cv cB wcel wa ccnfld ctopn cfv cB crest co cB
      ctopon cfv wcel vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv
      cF cfv cfv cmpt cfm co cfv cflim co wcel wph ccnfld ctopn cfv cB crest
      co cB ctopon cfv wcel vz cv cB wcel wph ccnfld ctopn cfv cc ctopon cfv
      wcel cB cc wss ccnfld ctopn cfv cB crest co cB ctopon cfv wcel ccnfld
      ctopn cfv cc ctopon cfv wcel wph ccnfld ctopn cfv ccnfld ctopn cfv eqid
      cnfldtopon a1i rmdiagcoordinate.4 cB ccnfld ctopn cfv cc resttopon
      syl2anc adantr adantr wph vz cv cB wcel wa ccnfld ctopn cfv cB crest co
      ccmp wcel vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF cfv
      cfv cmpt cfm co cfv cflim co wcel wph ccnfld ctopn cfv cB crest co ccmp
      wcel vz cv cB wcel rmdiagcoordinate.5 adantr adantr wph vz cv cB wcel wa
      cU cn cufil cfv wcel vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX
      vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph cU cn cufil cfv wcel
      vz cv cB wcel rmdiagcoordinate.6 adantr adantr wph vz cv cB wcel wa cn
      cB vn cn cX vn cv cF cfv cfv cmpt wf vz cv ccnfld ctopn cfv cB crest co
      cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph cn cB
      vn cn cX vn cv cF cfv cfv cmpt wf vz cv cB wcel wph cA cB vn cF cX
      rmdiagcoordinate.1 rmdiagcoordinate.2 rmdiagpoint adantr adantr wph vz
      cv cB wcel wa vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF
      cfv cfv cmpt cfm co cfv cflim co wcel simpr wph vz cv cB wcel wa cC ctb
      wcel vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF cfv cfv
      cmpt cfm co cfv cflim co wcel wph cC ctb wcel vz cv cB wcel
      rmdiagcoordinate.7 adantr adantr wph vz cv cB wcel wa cC ctg cfv ccnfld
      ctopn cfv cB crest co wceq vz cv ccnfld ctopn cfv cB crest co cU cB vn
      cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph cC ctg cfv
      ccnfld ctopn cfv cB crest co wceq vz cv cB wcel rmdiagcoordinate.8
      adantr adantr wph vz cv cB wcel wa cX cD wcel vz cv ccnfld ctopn cfv cB
      crest co cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel
      wph cX cD wcel vz cv cB wcel rmdiagcoordinate.3 adantr adantr wph vz cv
      cB wcel wa vm cv cK cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs
      va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn
      cU cin wral vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF
      cfv cfv cmpt cfm co cfv cflim co wcel wph vm cv cK cfv vs cv wcel vm vt
      cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv
      cmpt ccnv vb cv cima cmpo crn cU cin wral vz cv cB wcel
      rmdiagcoordinate.10 adantr adantr wph vz cv cB wcel wa cB cc wss vz cv
      ccnfld ctopn cfv cB crest co cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co
      cfv cflim co wcel wph cB cc wss vz cv cB wcel rmdiagcoordinate.4 adantr
      adantr wph vz cv cB wcel wa cn cn cK wf vz cv ccnfld ctopn cfv cB crest
      co cU cB vn cn cX vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph cn
      cn cK wf vz cv cB wcel rmdiagcoordinate.9 adantr adantr wph vz cv cB
      wcel wa vz cv cB wcel vz cv ccnfld ctopn cfv cB crest co cU cB vn cn cX
      vn cv cF cfv cfv cmpt cfm co cfv cflim co wcel wph vz cv cB wcel simpr
      adantr rmdiaglimit eqbrtrrd ex reximdva mpd $.
$}

${
  $d a b n s t m z x l $.
  $d a B $.
  $d a C $.
  $d a D $.
  $d a F $.
  $d a U $.
  $d a K $.
  $d a A $.
  $d b B $.
  $d b C $.
  $d b D $.
  $d b F $.
  $d b U $.
  $d b K $.
  $d b A $.
  $d n B $.
  $d n C $.
  $d n D $.
  $d n F $.
  $d n U $.
  $d n K $.
  $d n A $.
  $d s B $.
  $d s C $.
  $d s D $.
  $d s F $.
  $d s U $.
  $d s K $.
  $d s A $.
  $d t B $.
  $d t C $.
  $d t D $.
  $d t F $.
  $d t U $.
  $d t K $.
  $d t A $.
  $d m B $.
  $d m C $.
  $d m D $.
  $d m F $.
  $d m U $.
  $d m K $.
  $d m A $.
  $d z B $.
  $d z C $.
  $d z D $.
  $d z F $.
  $d z U $.
  $d z K $.
  $d z A $.
  $d x B $.
  $d x C $.
  $d x D $.
  $d x F $.
  $d x U $.
  $d x K $.
  $d x A $.
  $d l B $.
  $d l C $.
  $d l D $.
  $d l F $.
  $d l U $.
  $d l K $.
  $d l A $.
  $d x ph $.
  $d z ph $.
  rmdiagall.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagall.2 $e |- ( ph -> D C_ A ) $.
  rmdiagall.3 $e |- ( ph -> B C_ CC ) $.
  rmdiagall.4 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  rmdiagall.5 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagall.6 $e |- ( ph -> C e. TopBases ) $.
  rmdiagall.7 $e |- ( ph -> ( topGen ` C ) = ( ( TopOpen ` CCfld ) |`t B ) )
    $.
  rmdiagall.8 $e |- ( ph -> K : NN --> NN ) $.
  rmdiagall.9 $e |- ( ph -> A. l e. NN ( K ` ( l + 1 ) ) e. ( ZZ>= ` ( ( K ` l
    ) + 1 ) ) ) $.
  rmdiagall.10 $e |- ( ph -> A. s e. ( ran ( a e. D , b e. C |-> ( `' ( n e.
    NN |-> ( ( F ` n ) ` a ) ) " b ) ) i^i U ) E. t e. NN A. m e. ( ZZ>= ` t )
    ( K ` m ) e. s ) $.
  $( One strictly increasing sequence works simultaneously for every point of
    the countable set. $)
  rmdiagall $p |- ( ph -> ( K : NN --> NN /\ A. n e. NN ( K ` ( n + 1 ) ) e. (
    ZZ>= ` ( ( K ` n ) + 1 ) ) /\ A. x e. D E. z e. B ( n e. NN |-> ( ( ( F o.
    K ) ` n ) ` x ) ) ~~> z ) ) $=
    wph cn cn cK wf vn cv c1 caddc co cK cfv vn cv cK cfv c1 caddc co cuz cfv
      wcel vn cn wral vn cn vx cv vn cv cF cK ccom cfv cfv cmpt vz cv cli wbr
      vz cB wrex vx cD wral rmdiagall.8 wph vl cv c1 caddc co cK cfv vl cv cK
      cfv c1 caddc co cuz cfv wcel vl cn wral vn cv c1 caddc co cK cfv vn cv
      cK cfv c1 caddc co cuz cfv wcel vn cn wral rmdiagall.9 vl cv c1 caddc co
      cK cfv vl cv cK cfv c1 caddc co cuz cfv wcel vn cv c1 caddc co cK cfv vn
      cv cK cfv c1 caddc co cuz cfv wcel vl vn cn vl cv vn cv wceq vl cv c1
      caddc co cK cfv vn cv c1 caddc co cK cfv vl cv cK cfv c1 caddc co cuz
      cfv vn cv cK cfv c1 caddc co cuz cfv vl cv vn cv wceq vl cv c1 caddc co
      vn cv c1 caddc co cK vl cv vn cv wceq vl cv vn cv c1 caddc vl cv vn cv
      wceq id oveq1d fveq2d vl cv vn cv wceq vl cv cK cfv c1 caddc co vn cv cK
      cfv c1 caddc co cuz vl cv vn cv wceq vl cv cK cfv vn cv cK cfv c1 caddc
      vl cv vn cv wceq vl cv vn cv cK vl cv vn cv wceq id fveq2d oveq1d fveq2d
      eleq12d cbvralv sylib wph vn cn vx cv vn cv cF cK ccom cfv cfv cmpt vz
      cv cli wbr vz cB wrex vx cD wph vx cv cD wcel wa vz vt cA cB cC cD cU vm
      vn cF cK vx cv vs va vb wph cn cB cA cmap co cF wf vx cv cD wcel
      rmdiagall.1 adantr wph vx cv cD wcel wa cD cA vx cv wph cD cA wss vx cv
      cD wcel rmdiagall.2 adantr wph vx cv cD wcel simpr sseldd wph vx cv cD
      wcel simpr wph cB cc wss vx cv cD wcel rmdiagall.3 adantr wph ccnfld
      ctopn cfv cB crest co ccmp wcel vx cv cD wcel rmdiagall.4 adantr wph cU
      cn cufil cfv wcel vx cv cD wcel rmdiagall.5 adantr wph cC ctb wcel vx cv
      cD wcel rmdiagall.6 adantr wph cC ctg cfv ccnfld ctopn cfv cB crest co
      wceq vx cv cD wcel rmdiagall.7 adantr wph cn cn cK wf vx cv cD wcel
      rmdiagall.8 adantr wph vm cv cK cfv vs cv wcel vm vt cv cuz cfv wral vt
      cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima
      cmpo crn cU cin wral vx cv cD wcel rmdiagall.10 adantr rmdiagcoordinate
      ralrimiva 3jca $.
$}

${
  $d a b n s t m z x l k $.
  $d a B $.
  $d a C $.
  $d a D $.
  $d a F $.
  $d a U $.
  $d a A $.
  $d b B $.
  $d b C $.
  $d b D $.
  $d b F $.
  $d b U $.
  $d b A $.
  $d n B $.
  $d n C $.
  $d n D $.
  $d n F $.
  $d n U $.
  $d n A $.
  $d s B $.
  $d s C $.
  $d s D $.
  $d s F $.
  $d s U $.
  $d s A $.
  $d t B $.
  $d t C $.
  $d t D $.
  $d t F $.
  $d t U $.
  $d t A $.
  $d m B $.
  $d m C $.
  $d m D $.
  $d m F $.
  $d m U $.
  $d m A $.
  $d z B $.
  $d z C $.
  $d z D $.
  $d z F $.
  $d z U $.
  $d z A $.
  $d x B $.
  $d x C $.
  $d x D $.
  $d x F $.
  $d x U $.
  $d x A $.
  $d l B $.
  $d l C $.
  $d l D $.
  $d l F $.
  $d l U $.
  $d l A $.
  $d k B $.
  $d k C $.
  $d k D $.
  $d k F $.
  $d k U $.
  $d k A $.
  $d x ph $.
  $d z ph $.
  $d k ph $.
  $d l ph $.
  $d s ph $.
  $d m ph $.
  rmdiagbase.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagbase.2 $e |- ( ph -> D C_ A ) $.
  rmdiagbase.3 $e |- ( ph -> D ~<_ _om ) $.
  rmdiagbase.4 $e |- ( ph -> B C_ CC ) $.
  rmdiagbase.5 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  rmdiagbase.6 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagbase.7 $e |- ( ph -> |^| U = (/) ) $.
  rmdiagbase.8 $e |- ( ph -> C e. TopBases ) $.
  rmdiagbase.9 $e |- ( ph -> ( topGen ` C ) = ( ( TopOpen ` CCfld ) |`t B ) )
    $.
  rmdiagbase.10 $e |- ( ph -> C ~<_ _om ) $.
  $( Diagonal extraction from a fixed free ultrafilter and countable base. $)
  rmdiagbase $p |- ( ph -> E. k ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 )
    ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ A. x e. D E. z e. B ( n e. NN |-> ( (
    ( F o. k ) ` n ) ` x ) ) ~~> z ) ) $=
    wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co
      cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral
      vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv
      cima cmpo crn cU cin wral w3a vk wex cn cn vk cv wf vn cv c1 caddc co vk
      cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral vn cn vx cv
      vn cv cF vk cv ccom cfv cfv cmpt vz cv cli wbr vz cB wrex vx cD wral w3a
      vk wex wph vt cU vk vm vl va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt
      ccnv vb cv cima cmpo crn cU cin vs rmdiagbase.6 rmdiagbase.7 va vb cD cC
      vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin cU wss
      wph va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo
      crn cU inss2 a1i wph cC cD cU vn cF va vb rmdiagbase.3 rmdiagbase.10
      rmdiagcount rmdiagpick wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl
      cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv
      wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv
      cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a cn cn vk cv wf
      vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn
      cn wral vn cn vx cv vn cv cF vk cv ccom cfv cfv cmpt vz cv cli wbr vz cB
      wrex vx cD wral w3a vk wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl
      cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv
      wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv
      cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a cn cn vk cv wf
      vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn
      cn wral vn cn vx cv vn cv cF vk cv ccom cfv cfv cmpt vz cv cli wbr vz cB
      wrex vx cD wral w3a wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv
      vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel
      vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv
      cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a wa vx vz vt cA cB cC
      cD cU vm vn cF vk cv vs va vb vl wph cn cB cA cmap co cF wf cn cn vk cv
      wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel
      vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex
      vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo
      crn cU cin wral w3a rmdiagbase.1 adantr wph cD cA wss cn cn vk cv wf vl
      cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn
      wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va
      vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU
      cin wral w3a rmdiagbase.2 adantr wph cB cc wss cn cn vk cv wf vl cv c1
      caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral
      vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD
      cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin
      wral w3a rmdiagbase.4 adantr wph ccnfld ctopn cfv cB crest co ccmp wcel
      cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co
      cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral
      vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv
      cima cmpo crn cU cin wral w3a rmdiagbase.5 adantr wph cU cn cufil cfv
      wcel cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc
      co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv
      wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb
      cv cima cmpo crn cU cin wral w3a rmdiagbase.6 adantr wph cC ctb wcel cn
      cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz
      cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt
      cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima
      cmpo crn cU cin wral w3a rmdiagbase.8 adantr wph cC ctg cfv ccnfld ctopn
      cfv cB crest co wceq cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk
      cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm
      vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv
      cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a rmdiagbase.9 adantr
      wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc
      co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv
      wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb
      cv cima cmpo crn cU cin wral w3a wa cn cn vk cv wf vl cv c1 caddc co vk
      cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv
      cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va
      cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin wral wph cn cn
      vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv
      wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn
      wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima
      cmpo crn cU cin wral w3a simpr simp1d wph cn cn vk cv wf vl cv c1 caddc
      co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv
      vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn
      cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a
      wa cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1 caddc
      co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv
      wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb
      cv cima cmpo crn cU cin wral wph cn cn vk cv wf vl cv c1 caddc co vk cv
      cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv
      vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD cC vn cn va cv
      vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin wral w3a simpr
      simp2d wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1
      caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz
      cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt
      ccnv vb cv cima cmpo crn cU cin wral w3a wa cn cn vk cv wf vl cv c1
      caddc co vk cv cfv vl cv vk cv cfv c1 caddc co cuz cfv wcel vl cn wral
      vm cv vk cv cfv vs cv wcel vm vt cv cuz cfv wral vt cn wrex vs va vb cD
      cC vn cn va cv vn cv cF cfv cfv cmpt ccnv vb cv cima cmpo crn cU cin
      wral wph cn cn vk cv wf vl cv c1 caddc co vk cv cfv vl cv vk cv cfv c1
      caddc co cuz cfv wcel vl cn wral vm cv vk cv cfv vs cv wcel vm vt cv cuz
      cfv wral vt cn wrex vs va vb cD cC vn cn va cv vn cv cF cfv cfv cmpt
      ccnv vb cv cima cmpo crn cU cin wral w3a simpr simp3d rmdiagall ex
      eximdv mpd $.
$}

${
  $d n z x k c $.
  $d n B $.
  $d n D $.
  $d n F $.
  $d n U $.
  $d n A $.
  $d z B $.
  $d z D $.
  $d z F $.
  $d z U $.
  $d z A $.
  $d x B $.
  $d x D $.
  $d x F $.
  $d x U $.
  $d x A $.
  $d k B $.
  $d k D $.
  $d k F $.
  $d k U $.
  $d k A $.
  $d c B $.
  $d c D $.
  $d c F $.
  $d c U $.
  $d c A $.
  $d x ph $.
  $d z ph $.
  $d k ph $.
  $d c ph $.
  rmdiagfree.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiagfree.2 $e |- ( ph -> D C_ A ) $.
  rmdiagfree.3 $e |- ( ph -> D ~<_ _om ) $.
  rmdiagfree.4 $e |- ( ph -> B C_ CC ) $.
  rmdiagfree.5 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  rmdiagfree.6 $e |- ( ph -> U e. ( UFil ` NN ) ) $.
  rmdiagfree.7 $e |- ( ph -> |^| U = (/) ) $.
  $( The target compact subset of the complex plane has the required countable
    base. $)
  rmdiagfree $p |- ( ph -> E. k ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 )
    ) e. ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ A. x e. D E. z e. B ( n e. NN |-> ( (
    ( F o. k ) ` n ) ` x ) ) ~~> z ) ) $=
    wph vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa
      cn cn vk cv wf vn cv c1 caddc co vk cv cfv vn cv vk cv cfv c1 caddc co
      cuz cfv wcel vn cn wral vn cn vx cv vn cv cF vk cv ccom cfv cfv cmpt vz
      cv cli wbr vz cB wrex vx cD wral w3a vk wex vc ctb wph ccnfld ctopn cfv
      cB crest co c2ndc wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv
      cB crest co wceq wa vc ctb wrex wph cB rmdiagfree.4 rmrtsecond vc ccnfld
      ctopn cfv cB crest co is2ndc sylib wph vc cv ctb wcel vc cv com cdom wbr
      vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa wa vx vz cA cB vc
      cv cD cU vk vn cF wph cn cB cA cmap co cF wf vc cv ctb wcel vc cv com
      cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa
      rmdiagfree.1 adantr wph cD cA wss vc cv ctb wcel vc cv com cdom wbr vc
      cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa rmdiagfree.2 adantr
      wph cD com cdom wbr vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv
      ccnfld ctopn cfv cB crest co wceq wa wa rmdiagfree.3 adantr wph cB cc
      wss vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB
      crest co wceq wa wa rmdiagfree.4 adantr wph ccnfld ctopn cfv cB crest co
      ccmp wcel vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn
      cfv cB crest co wceq wa wa rmdiagfree.5 adantr wph cU cn cufil cfv wcel
      vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB
      crest co wceq wa wa rmdiagfree.6 adantr wph cU cint c0 wceq vc cv ctb
      wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq
      wa wa rmdiagfree.7 adantr wph vc cv ctb wcel vc cv com cdom wbr vc cv
      ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa wa vc cv ctb wcel vc cv
      com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wph vc
      cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest
      co wceq wa wa simpr simpld wph vc cv ctb wcel vc cv com cdom wbr vc cv
      ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa wa vc cv com cdom wbr vc
      cv ctg cfv ccnfld ctopn cfv cB crest co wceq wph vc cv ctb wcel vc cv
      com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa wa vc
      cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest
      co wceq wa wph vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld
      ctopn cfv cB crest co wceq wa wa simpr simprd simprd wph vc cv ctb wcel
      vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa
      wa vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq
      wph vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv ccnfld ctopn cfv cB
      crest co wceq wa wa wa vc cv ctb wcel vc cv com cdom wbr vc cv ctg cfv
      ccnfld ctopn cfv cB crest co wceq wa wph vc cv ctb wcel vc cv com cdom
      wbr vc cv ctg cfv ccnfld ctopn cfv cB crest co wceq wa wa simpr simprd
      simpld rmdiagbase rexlimddv $.
$}

${
  $d n z x k u $.
  $d n B $.
  $d n D $.
  $d n F $.
  $d n A $.
  $d z B $.
  $d z D $.
  $d z F $.
  $d z A $.
  $d x B $.
  $d x D $.
  $d x F $.
  $d x A $.
  $d k B $.
  $d k D $.
  $d k F $.
  $d k A $.
  $d u B $.
  $d u D $.
  $d u F $.
  $d u A $.
  $d x ph $.
  $d z ph $.
  $d k ph $.
  $d u ph $.
  rmdiag.1 $e |- ( ph -> F : NN --> ( B ^m A ) ) $.
  rmdiag.2 $e |- ( ph -> D C_ A ) $.
  rmdiag.3 $e |- ( ph -> D ~<_ _om ) $.
  rmdiag.4 $e |- ( ph -> B C_ CC ) $.
  rmdiag.5 $e |- ( ph -> ( ( TopOpen ` CCfld ) |`t B ) e. Comp ) $.
  $( Diagonal subsequence theorem. For functions taking values in a compact
    subset of the complex plane, every sequence admits a strictly increasing
    subsequence converging at each point of any prescribed countable subset of
    the domain. $)
  rmdiag $p |- ( ph -> E. k ( k : NN --> NN /\ A. n e. NN ( k ` ( n + 1 ) ) e.
    ( ZZ>= ` ( ( k ` n ) + 1 ) ) /\ A. x e. D E. z e. B ( n e. NN |-> ( ( ( F
    o. k ) ` n ) ` x ) ) ~~> z ) ) $=
    wph cn vu cv wcel vu cv cint c0 wceq wa cn cn vk cv wf vn cv c1 caddc co
      vk cv cfv vn cv vk cv cfv c1 caddc co cuz cfv wcel vn cn wral vn cn vx
      cv vn cv cF vk cv ccom cfv cfv cmpt vz cv cli wbr vz cB wrex vx cD wral
      w3a vk wex vu cn cufil cfv wph cn cvv wcel cn cn wss com cn cdom wbr cn
      vu cv wcel vu cv cint c0 wceq wa vu cn cufil cfv wrex cn cvv wcel wph
      nnex a1i cn cn wss wph cn ssid a1i com cn cdom wbr wph com cn cen wbr
      com cn cdom wbr cn com cen wbr com cn cen wbr nnenom cn com ensym ax-mp
      com cn endom ax-mp a1i cn cvv vu cn ufinffr syl3anc wph vu cv cn cufil
      cfv wcel cn vu cv wcel vu cv cint c0 wceq wa wa wa vx vz cA cB cD vu cv
      vk vn cF wph cn cB cA cmap co cF wf vu cv cn cufil cfv wcel cn vu cv
      wcel vu cv cint c0 wceq wa wa rmdiag.1 adantr wph cD cA wss vu cv cn
      cufil cfv wcel cn vu cv wcel vu cv cint c0 wceq wa wa rmdiag.2 adantr
      wph cD com cdom wbr vu cv cn cufil cfv wcel cn vu cv wcel vu cv cint c0
      wceq wa wa rmdiag.3 adantr wph cB cc wss vu cv cn cufil cfv wcel cn vu
      cv wcel vu cv cint c0 wceq wa wa rmdiag.4 adantr wph ccnfld ctopn cfv cB
      crest co ccmp wcel vu cv cn cufil cfv wcel cn vu cv wcel vu cv cint c0
      wceq wa wa rmdiag.5 adantr wph vu cv cn cufil cfv wcel cn vu cv wcel vu
      cv cint c0 wceq wa wa wa vu cv cn cufil cfv wcel cn vu cv wcel vu cv
      cint c0 wceq wa wph vu cv cn cufil cfv wcel cn vu cv wcel vu cv cint c0
      wceq wa wa simpr simpld wph vu cv cn cufil cfv wcel cn vu cv wcel vu cv
      cint c0 wceq wa wa wa cn vu cv wcel vu cv cint c0 wceq wph vu cv cn
      cufil cfv wcel cn vu cv wcel vu cv cint c0 wceq wa wa wa vu cv cn cufil
      cfv wcel cn vu cv wcel vu cv cint c0 wceq wa wph vu cv cn cufil cfv wcel
      cn vu cv wcel vu cv cint c0 wceq wa wa simpr simprd simprd rmdiagfree
      rexlimddv $.
$}
