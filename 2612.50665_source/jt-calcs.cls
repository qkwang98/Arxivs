%% This is a modified version of a class file to produce a document
%% containing calculations.
%% TU Kaiserslautern, Germany. JT - 2012.
%%
%% Requires the packages: ifthen, xcolor, amsmath, amssymb, ntheorem
%%   hyperref, cleveref, fancyhdr, setspace, titlesec, titletoc,
%%   geometry, enumitem, chngcntr, calc.
%%
%% The class provides the following options:
%%	 numsubsectitle - number subsections.
%%
%% The following options are inherited from jt-head:
%%   nocolour - turns off colour links in hyperref.
%%   subsecthmnum - use subsection numbering for theorems.
%%   twosided - sets the geometry package to swap the long margin on
%%              alternate pages.
%%   thmswap - produces theorem environments of the form 1. Theorem
%%             instead of Theorem 1.
%%   eqthmnum - numbers equations and theorems sequentially.
%%   skinny - wider page margins.

\NeedsTeXFormat{LaTeX2e}[1994/01/01]
\ProvidesClass{jt-calcs}[2012/06/13 v1 A Class File for Calculations]

%======================================================
% Initial Stuff for Conditionals & Colours
%======================================================
\RequirePackage{ifthen}
\newboolean{numsubsectitle}
\newboolean{skinnypage}
\newboolean{notitlebool}
\newboolean{noauthorbool}

%\setboolean{skinnypage}{false}

%======================================================
% Options For Class\Packages
%======================================================
\DeclareOption{numsubsectitle}{\setboolean{numsubsectitle}{true}}
\DeclareOption{skinny}{\setboolean{skinnypage}{true}}
\DeclareOption{notitle}{\setboolean{notitlebool}{true}}
\DeclareOption{noauthor}{\setboolean{noauthorbool}{true}}

\PassOptionsToClass{11pt,a4paper}{article}

\ProcessOptions

\LoadClass{article}

%======================================================
% Load Packages
%======================================================
\RequirePackage[sc]{mathpazo}

\RequirePackage{jt-head}
\RequirePackage{fancyhdr}
\RequirePackage{setspace}
\RequirePackage{titlesec}
\RequirePackage[dotinlabels]{titletoc}
\RequirePackage{geometry}
\RequirePackage{enumitem}
\RequirePackage{chngcntr}
\RequirePackage{calc}

% Font Packages
%\RequirePackage[OT1]{fontenc}


\ifthenelse{\boolean{skinnypage}}%
{ \geometry{a4paper,includeheadfoot,margin={30mm,15mm}} }%
{ \geometry{a4paper,includeheadfoot,margin=15mm} }

% Allow equations to spread over multiple pages
\allowdisplaybreaks

%======================================================
% Title Page
%======================================================
\newcommand{\Ex@title}{you forgot to set this!}
\newcommand{\Ex@author}{you forgot to set this!}
\newcommand{\Ex@date}{you forgot to set this!}
\newcommand{\exname}{}
\renewcommand{\title}[1]{\renewcommand{\Ex@title}{{#1}}}
\renewcommand{\author}[1]{\renewcommand{\Ex@author}{{#1}}}
\renewcommand{\date}[1]{\renewcommand{\Ex@date}{{#1}}}

\newcommand{\start}{}{}

\ifthenelse{\boolean{notitlebool}}
{
\AtBeginDocument{%
\fancyhf{}
\fancyhead[R]{\thepage}
\thispagestyle{empty}
\setstretch{1.2}
}
}
{
\AtBeginDocument%
{
	\fancyhf{}
	\fancyhead[R]{\thepage}
	\thispagestyle{empty}
	\setstretch{1.2}
	
	{\rule{0.85\linewidth}{0.2mm}\\[10pt]
	\centering
	\ifthenelse{\boolean{noauthorbool}}
		{
		 \begin{minipage}[c]{0.75\textwidth}
		 \centering\Large {\bf \Ex@title}
	 	 \end{minipage}\\[5pt]
		}
		{
		 \begin{minipage}[c]{0.75\textwidth}
		 \centering\Large {\bf \Ex@title}\\[6pt]
		 {\it \Ex@author}
	 	 \end{minipage}\\[10pt]
		}
	\rule{0.5\linewidth}{0.2mm}\\}
}
}

\edef\myindent{\the\parindent}

\renewenvironment{abstract}
{
   \bigskip
   \begin{center}
   \begin{minipage}[c]{0.85\textwidth}
   \setlength{\parindent}{\myindent}
   \noindent\small{\bf Abstract.}
}{
   \end{minipage}
   \end{center}
   \bigskip\bigskip
}

\newenvironment{acknowledgments}%
{\bigskip\noindent{\bf Acknowledgments:}}{}

%======================================================
% Table of Contents
%======================================================
\newlength{\tocleftlabelindent}
\newlength{\tocmarginindent}
\setlength{\tocleftlabelindent}{10mm}
\setlength{\tocmarginindent}{\parindent+\tocleftlabelindent}

\setcounter{tocdepth}{1}

\titlecontents{section}
[\tocmarginindent]
{}
{\contentslabel{\tocleftlabelindent}}
{}
{\titlerule*[1pc]{.}\contentspage}
[\contentsmargin{40mm}]

%======================================================
% Make Equation Numbering (section.number)
%======================================================
\numberwithin{equation}{section}
\renewcommand{\theequation}{\thesection.\arabic{equation}}

%======================================================
% Number Tables By Section
%======================================================
\counterwithin{table}{section}

%======================================================
% Fancyhdr and Titlesec Information
%======================================================
\setlength{\headheight}{15pt}
\pagestyle{fancy}

\titleformat{\section}[block]{\large\fillast}{\thesection.}{1em}{\bfseries}[\vspace{1mm}]
\titleformat{\chapter}[block]{\large\fillast}{\thesection.}{1em}{\bfseries}[\vspace{1mm}]

\ifthenelse{\boolean{numsubsectitle}}
{\titleformat{\subsection}[block]{\normalsize}{\thesubsection}{0.5em}{\itshape}[]
\titlespacing{\subsection}{0mm}{1.5em}{0.5em}[0mm]}
{\titleformat{\subsection}[block]{\normalsize}{}{0mm}{\itshape}[]
\titlespacing{\subsection}{0mm}{1.5em}{0.5em}[0mm]}

%\titleformat{\subsection}[block]{\normalsize}{$\blacktriangleright$}{0.5em}{\itshape}[\vspace{0mm}]

%======================================================
% Set \emptyset to be \varnothing
%======================================================
\renewcommand{\emptyset}{\varnothing}

%======================================================
% Beginning/End of Document
%======================================================
\newcommand\mscno[3]{%
\AtBeginDocument{%
{\let\thefootnote\relax\footnotetext{{\it #1 Mathematics Subject Classification}. Primary #2; Secondary #3.}}
}
}

\newcommand\keywords[1]{%
\AtBeginDocument{%
{\let\thefootnote\relax\footnotetext{{\it Keywords and phrases}. #1.}}
}
}

\newcommand{\address}[1]{\AtEndDocument{\par\sc{#1}}}

\newcommand{\email}[1]{\AtEndDocument{\par\it{Email:} \tt{#1}}}

















