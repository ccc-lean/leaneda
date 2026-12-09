module fsm_buf_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  input wire [1-1:0] out_ready,
  output wire [1-1:0] in_ready,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  reg [1-1:0] s;
  always @(posedge clk) begin
    if (rst) s <= 1'd0;
    else if (1'b1) s <= w__9;
  end
  reg [8-1:0] dat;
  always @(posedge clk) begin
    if (rst) dat <= 8'd0;
    else if (1'b1) dat <= w__12;
  end
  wire [1-1:0] w__0;
  assign w__0 = s ^ 1'd1;
  wire [1-1:0] w__1;
  assign w__1 = w__0 | out_ready;
  assign in_ready = w__1;
  assign out_valid = s;
  assign out_d = dat;
  wire [1-1:0] w__2;
  assign w__2 = s == 1'd1;
  wire [1-1:0] w__3;
  assign w__3 = out_ready & in_valid;
  wire [1-1:0] w__4;
  assign w__4 = out_ready ? 1'd0 : 1'd1;
  wire [1-1:0] w__5;
  assign w__5 = w__3 ? 1'd1 : w__4;
  wire [1-1:0] w__6;
  assign w__6 = s == 1'd0;
  wire [1-1:0] w__7;
  assign w__7 = in_valid ? 1'd1 : 1'd0;
  wire [1-1:0] w__8;
  assign w__8 = w__6 ? w__7 : s;
  wire [1-1:0] w__9;
  assign w__9 = w__2 ? w__5 : w__8;
  wire [1-1:0] w__10;
  assign w__10 = s ^ 1'd1;
  wire [1-1:0] w__11;
  assign w__11 = w__10 | out_ready;
  wire [8-1:0] w__12;
  assign w__12 = w__11 ? in_d : dat;
endmodule
