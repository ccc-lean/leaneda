module fifo2_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  input wire [1-1:0] out_ready,
  output wire [1-1:0] in_ready,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  reg [1-1:0] r0v;
  always @(posedge clk) begin
    if (rst) r0v <= 1'd0;
    else if (1'b1) r0v <= w__10;
  end
  reg [8-1:0] r0d;
  always @(posedge clk) begin
    if (rst) r0d <= 8'd0;
    else if (1'b1) r0d <= w__18;
  end
  reg [1-1:0] r1v;
  always @(posedge clk) begin
    if (rst) r1v <= 1'd0;
    else if (1'b1) r1v <= w__25;
  end
  reg [8-1:0] r1d;
  always @(posedge clk) begin
    if (rst) r1d <= 8'd0;
    else if (1'b1) r1d <= w__36;
  end
  wire [1-1:0] w__0;
  assign w__0 = r1v ^ 1'd1;
  wire [1-1:0] w__1;
  assign w__1 = r0v & out_ready;
  wire [1-1:0] w__2;
  assign w__2 = w__0 | w__1;
  assign in_ready = w__2;
  assign out_valid = r0v;
  assign out_d = r0d;
  wire [1-1:0] w__3;
  assign w__3 = r0v & out_ready;
  wire [1-1:0] w__4;
  assign w__4 = r1v | in_valid;
  wire [1-1:0] w__5;
  assign w__5 = r1v ^ 1'd1;
  wire [1-1:0] w__6;
  assign w__6 = r0v ^ 1'd1;
  wire [1-1:0] w__7;
  assign w__7 = w__5 & w__6;
  wire [1-1:0] w__8;
  assign w__8 = in_valid & w__7;
  wire [1-1:0] w__9;
  assign w__9 = w__8 ? 1'd1 : r0v;
  wire [1-1:0] w__10;
  assign w__10 = w__3 ? w__4 : w__9;
  wire [1-1:0] w__11;
  assign w__11 = r0v & out_ready;
  wire [8-1:0] w__12;
  assign w__12 = r1v ? r1d : in_d;
  wire [1-1:0] w__13;
  assign w__13 = r1v ^ 1'd1;
  wire [1-1:0] w__14;
  assign w__14 = r0v ^ 1'd1;
  wire [1-1:0] w__15;
  assign w__15 = w__13 & w__14;
  wire [1-1:0] w__16;
  assign w__16 = in_valid & w__15;
  wire [8-1:0] w__17;
  assign w__17 = w__16 ? in_d : r0d;
  wire [8-1:0] w__18;
  assign w__18 = w__11 ? w__12 : w__17;
  wire [1-1:0] w__19;
  assign w__19 = r0v & out_ready;
  wire [1-1:0] w__20;
  assign w__20 = r1v & in_valid;
  wire [1-1:0] w__21;
  assign w__21 = r1v ^ 1'd1;
  wire [1-1:0] w__22;
  assign w__22 = w__21 & r0v;
  wire [1-1:0] w__23;
  assign w__23 = in_valid & w__22;
  wire [1-1:0] w__24;
  assign w__24 = w__23 ? 1'd1 : r1v;
  wire [1-1:0] w__25;
  assign w__25 = w__19 ? w__20 : w__24;
  wire [1-1:0] w__26;
  assign w__26 = r0v & out_ready;
  wire [1-1:0] w__27;
  assign w__27 = r1v & in_valid;
  wire [1-1:0] w__28;
  assign w__28 = w__26 & w__27;
  wire [1-1:0] w__29;
  assign w__29 = r0v & out_ready;
  wire [1-1:0] w__30;
  assign w__30 = w__29 ^ 1'd1;
  wire [1-1:0] w__31;
  assign w__31 = r1v ^ 1'd1;
  wire [1-1:0] w__32;
  assign w__32 = w__31 & r0v;
  wire [1-1:0] w__33;
  assign w__33 = in_valid & w__32;
  wire [1-1:0] w__34;
  assign w__34 = w__30 & w__33;
  wire [8-1:0] w__35;
  assign w__35 = w__34 ? in_d : r1d;
  wire [8-1:0] w__36;
  assign w__36 = w__28 ? in_d : w__35;
endmodule
